"""Contracts for the packed search data. Bounds apply independently to each word."""
from inspect import getsource
from compiler import Grid
from bounds import certify, MAX
import jobs


def schema(fn, a):
    if fn is jobs.codes:
        return [(a[0], a[0])] + [(0, 1), (0, 31), (0, 31), (0, MAX)] * a[0]
    if fn is jobs.triangle:
        return [(1, 32)]*5 + [(0, 31)]*160 + [(0, MAX//10)]*10240
    if fn is jobs.shifts:
        return ([(a[0], a[0])] + ([(0, 7)]*2+[(0, MAX)]*25)*3 + [(0, 1)]*40
                + ([(0, MAX)] + [(0, MAX//8)]*40)*a[0])
    if fn is jobs.charge:
        # Keep the number of trips and successor graph fixed per timetable.
        # Charge rates, prices, and costs can vary independently.
        limits = [(x, x) for x in a]
        for base in range(1, len(a), a[0]):
            for j in range(a[base]):
                p = base + 1 + 5*j
                limits[p:p+3] = [(0, 1260), (0, 1260), (0, MAX//349)]
                limits[p+4] = (0, 1260)
        return limits
    raise ValueError('supply input bounds for this function')


def compile_job(job, a):
    name, fn, count, words, steps, width, _ = job
    limits = schema(fn, a)
    if len(a) != len(limits) or any(not l <= v <= h for v, (l, h) in zip(a, limits)):
        raise ValueError(name+' is outside the declared input family')
    return certify(getsource(fn), Grid(count, words, steps, width), limits)
