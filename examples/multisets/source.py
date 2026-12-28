"""Ordinary SymPy combinatorial counting calls."""
from sympy.functions.combinatorial.numbers import nC


def inventory_counts(queries):
    return [nC(inventory, size) for inventory, size in queries]


def inventory_loop(queries):
    answers = []
    for inventory, size in queries:
        answers.append(nC(inventory, size))
    return answers
