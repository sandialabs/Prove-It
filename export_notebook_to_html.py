import os
import re
import datetime
import lxml
import base64
import time
import nbformat
from nbconvert.preprocessors import Preprocessor
from nbconvert import HTMLExporter, TemplateExporter
import proveit

# regular expression for finding 'a' html tags; trivially adapted from
# http://haacked.com/archive/2004/10/25/usingregularexpressionstomatchhtml.aspx/
atag_re = r"""<a((\s+\w+(\s*=\s*(?:".*?"|'.*?'|[\^'">\s]+))?)+\s*|\s*)/?>"""
imgtag_re = r"""<img((\s+\w+(\s*=\s*(?:".*?"|'.*?'|[\^'">\s]+))?)+\s*|\s*)/?>"""

class ProveItHTMLPreprocessor(Preprocessor):
    '''
    The Prove-It HTML processor will change links from ipynb
    to html and remove "target=blank".  Further, it is used to
    consolidate style information.
    '''

    def __init__(self, strip_links=False, make_images_inline=False):
        self.strip_links = strip_links
        self.make_images_inline = make_images_inline
        self.path = '.'

    def _process_atags(self, text):
        '''
        Search the text for html a-tags of the ProveItLink class.
        For each of these, replace .ipynb with .html and remove
        any target='_blank' (so it does not create a new tab
        in the browser).  Return the new version of the text.
        '''
        new_text = ''
        last_pos = 0
        text = str(text)
        for atag_match in re.finditer(atag_re, text):
            atag = text[atag_match.start():atag_match.end()]
            new_text += text[last_pos:atag_match.start()]
            # parse the a tag with a xml parser
            atag_root = lxml.etree.fromstring(atag + '</a>')
            if 'class' in atag_root.attrib and atag_root.attrib['class'] == 'ProveItLink':
                if '.ipynb' in atag_root.attrib['href']:
                    # replace the .ipynb extension in the href with .html
                    atag_root.attrib['href'] = atag_root.attrib['href'].replace(
                        '.ipynb', '.html')
                    # also, if the .ipynb link uses target='blank', nix that.
                    if 'target' in atag_root.attrib and atag_root.attrib['target'] == '_blank':
                        atag_root.attrib.pop('target')
                    atag = lxml.etree.tostring(atag_root)
                    if atag[-2:] != b'/>':
                        raise Exception(
                            "Expecting '/>' at end of remade xml a-tag")
                    # remove the / before >
                    atag = atag[:-2].decode('ascii') + '>'
            if not self.strip_links:
                new_text += atag
            last_pos = atag_match.end()
        new_text += text[last_pos:]
        if self.strip_links:
            # strip the </a>'s as well as the <a ...>'s
            return re.sub('</a>', '', new_text)
        else:
            return new_text

    def _remove_tags(self, text):
        '''
        Remove html tags from the text.
        '''
        p = re.compile(r'<.*?>')
        return p.sub('', text)

    def _inline_images(self, text):
        '''
        Convert imported images to inline pngs.
        '''
        new_text = ''
        last_pos = 0
        text = str(text)
        for imgtag_match in re.finditer(imgtag_re, text):
            imgtag = text[imgtag_match.start():imgtag_match.end()]
            # print imgtag
            new_text += text[last_pos:imgtag_match.start()]
            # parse the img tag with a xml parser
            imgtag_root = lxml.etree.fromstring(imgtag)
            if 'src' in imgtag_root.attrib:
                png = open(
                    os.path.join(
                        self.path,
                        imgtag_root.attrib['src']),
                    'rb').read()
                imgtag_root.attrib['src'] = "data:image/png;base64,%s" % base64.b64encode(
                    png)
                imgtag = lxml.etree.tostring(imgtag_root)
            # print imgtag
            new_text += imgtag
            last_pos = imgtag_match.end()
        new_text += text[last_pos:]
        return new_text

    def preprocess(self, nb, resources):
        proveit_path = os.path.split(proveit.__file__)[0]
        new_cells = []
        empty_cells = []  # skip empty cells at the end for a cleaner look
        title = None  # take the first line of the first cell to be the title
        for cell in nb.cells:
            cell = cell.copy()  # copy the cell and possibly edit the copy
            if cell.cell_type == 'markdown':
                if title is None:
                    title = self._remove_tags(cell.source.split('\n')[0])
                # process a-tags in markdown cell source, as well as LaTeX.
                # self._process_latex(self._process_atags(cell.source))
                cell.source = self._process_atags(cell.source)
            if cell.cell_type == 'code':
                if len(cell.source) == 0:
                    # an empty cell.  if it is at the end, these will be
                    # skipped altogether for a cleaner look
                    empty_cells.append(cell)
                    continue
                if 'outputs' in cell:
                    for output in cell['outputs']:
                        if 'data' in output and 'text/html' in output.data:
                            # process a-tags in html output
                            output.data['text/html'] = self._process_atags(
                                output.data['text/html'])
                            if self.make_images_inline:
                                # make all images inline
                                output.data['text/html'] = self._inline_images(
                                    output.data['text/html'])
            if len(empty_cells) > 0:
                # fill in empty cells which are not at the end
                new_cells.extend(empty_cells)
                empty_cells = []
            new_cells.append(cell)
        nb.cells = new_cells
        resources['today'] = str(datetime.datetime.today()).split()[0]
        resources['title'] = title
        index_path = os.path.join(proveit_path, '..', '..', 'index.html')
        logo_path = os.path.join(proveit_path, '..', '..', 'pv_it.png')
        if self.path == '':
            self.path = '.'
        relpath_to_index = os.path.relpath(index_path, self.path)
        relpath_to_logo = os.path.relpath(logo_path, self.path)
        resources['relpath_to_index'] = relpath_to_index
        resources['relpath_to_logo'] = relpath_to_logo
        return nb, resources

def generate_css_and_js_if_missing(path):
    # check the notebook.css and notebook.js file if missing
    do_recurse = False
    for ext in ('css', 'js'):
        filename = os.path.join(path, f'notebook.{ext}')
        if not os.path.isfile(filename):
            # create a notebook.css or notebook.js that links to a
            # css/js file of the same name in the directory above it.
            with open(filename, 'wt') as f:
                if ext == 'css':
                    f.write('@import url("../notebook.css")\n')
                else:
                    f.write('<script src="../notebook.js"></script>\n')
            do_recurse = True
    if do_recurse:
        generate_css_and_js_if_missing(os.path.split(path)[0])

TemplateExporter.extra_template_basedirs = ['templates']
html_exporter = HTMLExporter(preprocessors=[ProveItHTMLPreprocessor()],
                             template_name='proveit_html')

def export_notebook_to_html(
        notebook_path,
        nb=None,
        strip_links=False,
        make_images_inline=False):
    '''
    Export the notebook to html provided the notebook path.
    The notebook object (nb) may be provided, or it will be
    read in from the file.
    '''
    start_time = time.time()
    orig_strip_links = html_exporter.preprocessors[0].strip_links
    orig_make_images_inline = html_exporter.preprocessors[0].make_images_inline
    try:
        html_exporter.preprocessors[0].strip_links = strip_links
        html_exporter.preprocessors[0].make_images_inline = make_images_inline
        html_exporter.preprocessors[0].path = os.path.split(notebook_path)[0]
        if nb is None:
            # read in if it wasn't provided
            with open(notebook_path, encoding='utf8') as f:
                nb = nbformat.read(f, as_version=4)
        # export to HTML
        (body, resources) = html_exporter.from_notebook_node(nb)
        with open(os.path.splitext(notebook_path)[0] + '.html', 'wt',
                  encoding='utf8') as f:
            f.write(body)
        # add notebook.css and notebook.hs if needed
        generate_css_and_js_if_missing(
            os.path.split(notebook_path)[0])  
    finally:
        html_exporter.preprocessors[0].strip_links = orig_strip_links
        # revert back to what it was
        html_exporter.preprocessors[0].make_images_inline = orig_make_images_inline
    print(
        'Exported',
        notebook_path,
        'to HTML in %0.2f seconds' %
        (time.time() -
         start_time))