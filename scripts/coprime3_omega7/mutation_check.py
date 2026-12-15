#!/usr/bin/env python3
"""Mutation test for interval_cert.py (session 213): drop one primitive vector (5 random ones per prime set, seed 213);
the exact closability test must then fail (every primitive is needed, so a vacuous checker would be caught).
Session 213: 20 mutants, 20 caught.
Usage: python3 -I mutation_check.py notes/data/coprime3-omega7-witnesses.txt
"""
import sys
import os
import random

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cover_tree import load  # noqa: E402
from interval_cert import make  # noqa: E402

sets = load(sys.argv[1])
random.seed(213)
caught = tried = 0
for primes in sorted(sets):
    prims = sorted(sets[primes])
    for idx in random.sample(range(len(prims)), 5):
        tried += 1
        try:
            make(primes, prims[:idx] + prims[idx + 1:])
            print('NOT CAUGHT', primes[-1], prims[idx])
        except AssertionError:
            caught += 1
print('mutants (one primitive dropped):', tried, 'caught:', caught)
sys.exit(0 if caught == tried else 1)
