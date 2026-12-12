"""Supplementary check of the small-link lemma, independent of the table.

Appending each possible independent neighbourhood generates all labelled
triangle-free graphs exactly once. Isolates pad smaller graphs to order 7.
"""
from itertools import combinations


def triangle_free(L=()):
    d = len(L)
    if d == 7:
        yield L
        return
    for X in range(1 << d):
        if any((X >> i) & 1 and X & row for i, row in enumerate(L)):
            continue
        rows = tuple(row | (((X >> i) & 1) << d) for i, row in enumerate(L))
        yield from triangle_free(rows + (X,))


def defect_at_least_two(L):
    edges = [(i, j) for i, j in combinations(range(len(L)), 2) if L[i] >> j & 1]
    # Fix the last vertex on side 0 to break complementation symmetry.
    for cut in range(1 << (len(L) - 1)):
        uncut = 0
        for i, j in edges:
            if ((cut >> i) ^ (cut >> j)) & 1:
                continue
            uncut += 1
            if uncut == 2:
                break
        if uncut <= 1:
            return False
    return True


if __name__ == '__main__':
    count = 0
    for link in triangle_free():
        if defect_at_least_two(link):
            raise SystemExit(f"REJECT link {link}")
        count += 1
    if count != 133501:
        raise SystemExit(f"REJECT link count {count}")
    print(f"Links: {count} labelled triangle-free graphs of order 7, all defects <= 1")
