from proveit import Function, Literal


class Distinct(Function):
    '''
    The Distinct operation defines a property for any collection.
    It evaluates to True iff the elements are all unique;
    that is, any pair of the given elements are not equal to each other.
    '''
    _operator_ = Literal('distinct', r'\textrm{distinct}', theory=__file__)

    def __init__(self, *elements, styles=None):
        Function.__init__(self, Distinct._operator_, elements,
                          styles=styles)


class AllDistinct(Function):
    '''
    AllDistinct(S) represents the claim that all items of the
    sequence S are distinct --- i.e., for a sequence
    S = (x_1, ..., x_n),

        for all i, j in {1, ..., n}, i != j => x_i != x_j.

    For example, AllDistinct((1, 2, 3)) is True, while
    AllDistinct((1, 2, 2)) is False. S should be an ExprTuple (or an
    abstract variable standing for one). AllDistinct is NOT meant to be
    applied to a Set: the elements of a set are distinct by definition
    and {1, 2, 2} = {1, 2}, so a definition in terms of a Set
    enumeration would be inconsistent. See the all_distinct_def axiom.
    This is closely related to the Distinct() class defined further
    above, which accepts a variable number of arguments, each of which
    is an 'item' to be compared to the other arguments.

    '''

    _operator_ = Literal('AllDistinct', r'\textrm{AllDistinct}',
                         theory=__file__)

    def __init__(self, S, *, styles=None):
        '''
        Initialize AllDistinct(S), the claim that all elements of S
        are distinct.
        '''

        super().__init__(AllDistinct._operator_, S, styles=styles)
        self.set = S

    def _function_formatted(self, format_type, **kwargs):
        from proveit._core_.expression.composite.expr_tuple import ExprTuple
        formatted_operator = self.operator.formatted(format_type, fence=True)
        lparen = r'\left(' if format_type=='latex' else '('
        rparen = r'\right)' if format_type=='latex' else ')'
        if (hasattr(self, 'operand') and 
                not isinstance(self.operand, ExprTuple)):
            formatted_operand = self.operand.formatted(
                    format_type, fence=True) # prev False
        else:
            formatted_operand = self.operands.formatted(
                    format_type, fence=True, sub_fence=False) # prev both False

        return (formatted_operator + lparen + formatted_operand + rparen)
