#!/usr/bin/env python3
"""Mutation test of verify_correia.py: planted faults must be caught.

Exits non-zero unless the clean run passes and every mutant fails.
"""
# Standard Library
import argparse
import contextlib
import copy
import io
import os
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# First Party
import verify_correia as vc  # noqa: E402


def run(txt, outfile):
    argv = ['-o', outfile, '-j', '2', '-q', '30', '-l', '3']
    if txt:
        argv = ['-t', txt] + argv
    with contextlib.redirect_stdout(io.StringIO()):
        return vc.main(argv)


def mutants():
    base = copy.deepcopy(vc.SEEDS)
    for c in base:
        for name, edit in (
                ('numerator + 7', lambda s: s.update(num=s['num'] + 7)),
                ('numerator + 1', lambda s: s.update(num=s['num'] + 1)),
                ('numerator * 7 mod q',
                 lambda s: s.update(num=s['num'] * 7 % s['den'])),
                ('last digit bumped', lambda s: s.update(
                    lines=[s['lines'][0], s['lines'][1][:-1] + '4'])),
                ('endpoints swapped',
                 lambda s: s.update(ends=(s['ends'][1], s['ends'][0] + 1))),
        ):
            seeds = copy.deepcopy(base)
            edit(seeds[c])
            yield f'c={c} {name}', seeds
    yield 'clean', base


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-t', '--txt', default=None,
                        help='optional pdftotext output of Correia v2.0 PDF')
    args = parser.parse_args(argv)
    bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        outfile = os.path.join(tmp, 'receipt.json')
        for name, seeds in mutants():
            vc.SEEDS = seeds
            rc = run(args.txt, outfile)
            want = 0 if name == 'clean' else 1
            ok = rc == want
            bad += not ok
            print(('PASS ' if ok else 'FAIL ') + f'{name}: rc={rc}')
    print(f'mutation failures={bad}')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
