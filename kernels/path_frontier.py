"""Emit a checked C++20 resource transition and a sparse DAG recurrence."""
from pathlib import Path
if __package__:
    from .compiler import Grid, Lower, _CHECKS
else:
    from compiler import Grid, Lower, _CHECKS


def emit_frontier(source):
    """Compile step(i, a) for node i and [prior resource, node cost].

    Returns the contents of one self-contained C++ header. Only the
    restricted integer frontend is used. Source is parsed, never executed.
    """
    body = Lower(Grid(1, 2), True).emit(source)
    template = Path(__file__).with_name("path_frontier.hpp.in").read_text()
    return template.replace("/*CHECKS*/", _CHECKS).replace("/*STEP*/", body)
