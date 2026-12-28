import argparse
import json
from . import read, check


def main():
    p = argparse.ArgumentParser()
    p.add_argument("snapshot")
    p.add_argument("plan")
    args = p.parse_args()
    try:
        result = check(read(args.snapshot), read(args.plan))
    except (OSError, ValueError) as e:
        p.error(str(e))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
