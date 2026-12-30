def copying(word: str, width: int) -> list[str]:
    result: list[str] = []
    rest = word
    for i in range(0, len(word), width):
        result.append(rest[:width])
        rest = rest[width:]
    return result


def indexed(word: str, width: int) -> list[str]:
    return [word[i:i + width] for i in range(0, len(word), width)]


def chunks(word: str, width: int) -> list[str]:
    if width > 0:
        return indexed(word, width)
    return copying(word, width)
