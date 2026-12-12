"""Check the three amended records with sets and explicit colour tuples.

This auxiliary check needs only the final table. Removing the six suffix
words and decreasing the counts must recover the old uncompressed digest.
Vertices are zero-based. An outer edge is (x,y), a cross type is (x,S).
"""
import gzip
import hashlib
from itertools import combinations, combinations_with_replacement

OLD = '6a8a27ced64ff9aebd533077bdbe6e63e43fe2b2eabd48b2b4c44a526ff8cfc9'
PATCH = {
    2136: (37, ['467635000']),
    10543: (46, ['567521433', '568521343']),
    37738: (45, ['557538976', '998918853', '889819935']),
}


def check_record(number, line):
    row = line.decode('ascii').split()
    q, added = PATCH[number]
    words = row[10:]
    if len(words) != int(row[9]) or words[q:] != added or len(set(words)) != len(words):
        raise SystemExit(f'Unexpected witnesses on line {number}')
    V = range(9)
    N = [{j for j in V if int(mask) & (1 << j)} for mask in row[:9]]
    edges = {(x, y) for x, y in combinations(V, 2) if y in N[x]}
    triangles = [set(T) for T in combinations(V, 3)
                 if all(e in edges for e in combinations(T, 2))]
    # Possible outer neighbours of one link vertex, then of two adjacent
    # link vertices. Equal neighbourhoods are allowed if independent.
    subsets = [{i for i in V if mask & (1 << i)} for mask in range(512)]
    legal = [L for L in subsets if not any(t <= L for t in triangles)]
    common = [L & M for L, M in combinations_with_replacement(legal, 2)
              if not any(x in L and y in L and x in M and y in M for x, y in edges)]
    for word in added:
        pivot = {x: int(d)-1 for x, d in enumerate(word) if d != '0'}
        red = {tuple(sorted(e)) for e in pivot.items()}
        if not red <= edges or len(red) != len(pivot):
            raise SystemExit(f'Bad pivots in {word}')
        if any(sum(x in T and y in T for x, y in red) in (0, 3) for T in triangles):
            raise SystemExit(f'Monochromatic outer triangle in {word}')
        for L in legal:
            blue = {x for x in L if pivot.get(x) in L}
            for x, y in edges:
                if x in L and y in L and (x in blue) == (y in blue) == ((x, y) not in red):
                    raise SystemExit(f'Failed one-link-vertex test for {word}')
        if any(pivot.get(x) in I for I in common for x in I):
            raise SystemExit(f'Failed two-link-vertex test for {word}')

    def collisions(rows):
        cols = {('link',): (True,) * len(rows)}
        for x, y in sorted(edges):
            cols[x, y] = tuple(int(w[x]) != y+1 and int(w[y]) != x+1 for w in rows)
        for x in V:
            for S in sorted({tuple(sorted(L & N[x])) for L in legal if x in L}):
                if not S and any(w[x] == '0' for w in rows):
                    continue
                cols[x, S] = tuple(int(w[x])-1 in S for w in rows)
        pairs = []
        for a, b in combinations(cols, 2):
            if a[0] == b[0] and isinstance(a[1], tuple) and isinstance(b[1], tuple):
                continue
            if cols[a] == cols[b]:
                pairs.append((a, b))
        return pairs

    before = collisions(words[:q])
    if not before or collisions(words):
        raise SystemExit(f'Unexpected comparisons on line {number}')
    for word in added:
        if not collisions([w for w in words if w != word]):
            raise SystemExit(f'Redundant patch word {word}')
    print(f'Patch line {number}: {q} -> {len(words)}, collisions {len(before)} -> 0, '
          f'neighbourhoods {len(legal)}, adjacent pairs {len(common)}')
    row[9] = str(q)
    return (' '.join(row[:10+q]) + '\n').encode('ascii')


if __name__ == '__main__':
    old = hashlib.sha256()
    with gzip.open('evidence/schemes9.txt.gz', 'rb') as table:
        for n, record in enumerate(table, 1):
            old.update(check_record(n, record) if n in PATCH else record)
    if old.hexdigest() != OLD:
        raise SystemExit('The original table digest was not recovered')
    print('Recovered original uncompressed SHA-256:', OLD)
