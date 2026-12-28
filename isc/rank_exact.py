"""Standalone Lean source for exact rank counts, critical values and shift intervals."""
from pathlib import Path


def source():
    """Append a Lean caller to this source and check the complete file with Lean 4.35."""
    here = Path(__file__).resolve().parent
    trial = here.parent / 'examples' / 'shift'
    parts = (trial/'Spec.lean', trial/'Interval.lean', trial/'Blue.lean', here/'RankExact.lean')
    return ''.join(path.read_text(encoding='utf-8') + '\n' for path in parts)


if __name__ == '__main__':
    print(source(), end='')
