"""Standalone Lean source for exact rank counts, critical values and shift intervals."""
from pathlib import Path


def periodic_core():
    """Reuse the archived interpolation proof against the worker's own prefix API.

    Keep the trial immutable. Require a unique span of declarations and
    recheck it together with the rest of the generated Lean worker.
    """
    path = Path(__file__).resolve().parents[1] / 'examples/shift/Blue.lean'
    text = path.read_text(encoding='utf-8')
    start = '-- The product of the first d numerator factors'
    end = '-- For an initial guess only'
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) >= text.index(end):
        raise ValueError('unexpected rank interpolation source')
    return 'namespace Periodic\nopen RankTail\n' + text[text.index(start):text.index(end)] + 'end Periodic'


def source():
    """Append a Lean caller to this source and check the complete file with Lean 4.35."""
    here = Path(__file__).resolve().parent
    trial = here.parent / 'examples' / 'shift'
    parts = (trial/'Spec.lean', trial/'Interval.lean', trial/'Blue.lean',
             here/'FixedMemo.lean', here/'RankExact.lean')
    return ''.join(path.read_text(encoding='utf-8') + '\n' for path in parts)


if __name__ == '__main__':
    print(source(), end='')
