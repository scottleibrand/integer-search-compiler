"""Exercise the upstream module suite with the public wrap binding replaced."""
import unittest
from adapter import wrap
from test import test_textwrap

test_textwrap.wrap = wrap
unittest.main(module=test_textwrap)
