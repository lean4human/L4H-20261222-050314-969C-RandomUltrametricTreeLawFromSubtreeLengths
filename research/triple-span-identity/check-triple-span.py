from itertools import combinations, product

vertices = tuple(range(4))
possible_edges = tuple(combinations(vertices, 2))
weights = {edge: i + 1 for i, edge in enumerate(possible_edges)}

def reachable(edges, a, b):
    seen = {a}
    while True:
        expanded = seen | {y for x, y in edges if x in seen}
        expanded |= {x for x, y in edges if y in seen}
        if expanded == seen:
            return b in seen
        seen = expanded

def span(edges, points):
    return sum(weights[e] for e in edges
               if any(not reachable(edges - {e}, a, b)
                      for a, b in combinations(set(points), 2)))

connected = tests = 0
for mask in product((False, True), repeat=len(possible_edges)):
    edges = {e for e, present in zip(possible_edges, mask) if present}
    if not all(reachable(edges, 0, v) for v in vertices):
        continue
    connected += 1
    for a, b, c in product(vertices, repeat=3):
        assert 2 * span(edges, (a, b, c)) == sum(
            span(edges, pair) for pair in ((a, b), (a, c), (b, c)))
        tests += 1
print(f"connected graphs={connected}, ordered triples={tests}, failures=0")
edges = {(0, 1), (0, 2), (0, 3)}
print("star", [span(edges, t) for t in [(1, 2), (1, 3), (2, 3), (1, 2, 3)]])
