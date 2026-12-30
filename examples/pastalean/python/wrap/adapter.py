"""Narrow specialization for the default public textwrap.wrap call."""
import textwrap
from kernel import chunks


def eligible(text, width):
    return (type(text) is str and type(width) is int and 0 < width < len(text)
            and len(text) >= 4096 and text.isascii() and '-' not in text
            and ' ' not in text and text.isprintable())


def wrap(text, width=70, **kwargs):
    if not kwargs and eligible(text, width):
        return chunks(text, width)
    return textwrap.wrap(text, width, **kwargs)
