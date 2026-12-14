#!/usr/bin/env python3
"""
Standalone independent verification of the disproof of Kim-Lew Conjecture 8.1
(`kim-lew-1912-12605-c81`, `answer = false`) directly against the exact definitions
in `spec/Defs.lean`.
"""

from collections import deque
from itertools import combinations


def powerset(iterable):
    items = sorted(iterable)
    for r in range(len(items) + 1):
        for comb in combinations(items, r):
            yield frozenset(comb)


# --- 1. Exact Mirror of `spec/Defs.lean` Definitions ---

def is_simplicial_complex(X: set[frozenset[int]]) -> bool:
    for tau in X:
        for sigma in powerset(tau):
            if sigma not in X:
                return False
    return True


def is_maximal_face(X: set[frozenset[int]], tau: frozenset[int]) -> bool:
    if tau not in X:
        return False
    return not any(tau < eta for eta in X)


def is_free_face_in(X: set[frozenset[int]], sigma: frozenset[int], tau: frozenset[int]) -> bool:
    if sigma not in X or not is_maximal_face(X, tau) or not (sigma <= tau):
        return False
    for tau_p in X:
        if is_maximal_face(X, tau_p) and sigma <= tau_p and tau_p != tau:
            return False
    return True


def all_elem_d_collapses(d: int, X: set[frozenset[int]]):
    """Yield (sigma, tau, X_next) for all valid `ElemDCollapse d X X_next`."""
    max_faces = [tau for tau in X if is_maximal_face(X, tau)]
    for sigma in X:
        if len(sigma) <= d:
            containers = [tau for tau in max_faces if sigma <= tau]
            if len(containers) == 1:
                tau = containers[0]
                X_next = {eta for eta in X if not (sigma <= eta <= tau)}
                yield sigma, tau, X_next


def is_indep_set(adj_fn, I: frozenset[int]) -> bool:
    for u in I:
        for v in I:
            if adj_fn(u, v):
                return False
    return True


def indep_bounded_complex(m: int, adj_fn, n: int) -> set[frozenset[int]]:
    V = range(m)
    indep_n = [
        frozenset(c) for c in combinations(V, n)
        if is_indep_set(adj_fn, frozenset(c))
    ]
    res = set()
    for U in powerset(V):
        if not any(I <= U for I in indep_n):
            res.add(U)
    return res


def simplicial_link(X: set[frozenset[int]], tau: frozenset[int]) -> set[frozenset[int]]:
    return {
        sigma for sigma in X
        if sigma.isdisjoint(tau) and (sigma | tau) in X
    }


def has_max_degree_at_most(m: int, adj_fn, delta: int) -> bool:
    for v in range(m):
        N = {u for u in range(m) if adj_fn(v, u)}
        if len(N) > delta:
            return False
    return True


# --- 2. Independent GF(2) Reduced Homology Check ---

def gf2_rank(rows: list[int]) -> int:
    basis: dict[int, int] = {}
    for row in rows:
        x = row
        while x:
            lsb = x & -x
            b = lsb.bit_length() - 1
            if b in basis:
                x ^= basis[b]
            else:
                basis[b] = x
                break
    return len(basis)


def reduced_betti_gf2(X: set[frozenset[int]], max_dim: int) -> dict[int, int]:
    """Compute reduced Betti numbers tilde_beta_k(X; F_2) for -1 <= k <= max_dim."""
    if not X:
        return {}
    by_dim: dict[int, list[tuple[int, ...]]] = {}
    for face in X:
        d = len(face) - 1
        by_dim.setdefault(d, []).append(tuple(sorted(face)))
    for d in by_dim:
        by_dim[d].sort()

    ranks: dict[int, int] = {}
    # Augmented boundary d_0: C_0 -> C_{-1} = F_2({()})
    for d in range(0, max_dim + 2):
        dom = by_dim.get(d, [])
        cod = by_dim.get(d - 1, [])
        idx_cod = {s: i for i, s in enumerate(cod)}
        rows = []
        for s in dom:
            mask = 0
            for pos in range(len(s)):
                bd_face = s[:pos] + s[pos + 1:]
                mask ^= (1 << idx_cod[bd_face])
            rows.append(mask)
        ranks[d] = gf2_rank(rows)

    betti = {}
    for d in range(-1, max_dim + 1):
        dim_Cd = len(by_dim.get(d, []))
        ker_d = dim_Cd - ranks.get(d, 0)
        im_dp1 = ranks.get(d + 1, 0)
        betti[d] = ker_d - im_dp1
    return betti


def main():
    m, delta, n = 10, 3, 4
    A = frozenset({0, 1, 2})
    P = frozenset({4, 6, 9})
    Q = frozenset({5, 7, 8})
    W = frozenset({3}) | P | Q
    OMEGA = P | Q
    M1 = frozenset({3}) | P
    M2 = frozenset({3}) | Q

    edges = {
        frozenset({0, 3}), frozenset({1, 3}), frozenset({2, 3}),
        frozenset({0, 4}), frozenset({0, 5}), frozenset({4, 5}),
        frozenset({1, 6}), frozenset({1, 7}), frozenset({6, 7}),
        frozenset({2, 8}), frozenset({2, 9}), frozenset({8, 9}),
        frozenset({5, 6}), frozenset({7, 9}), frozenset({4, 8}),
    }
    assert len(edges) == 15

    def adj(u: int, v: int) -> bool:
        return u != v and frozenset({u, v}) in edges

    # Check SimpleGraph axioms & Hypotheses of LinkCollapsibilityConjecture
    for u in range(m):
        assert not adj(u, u), "Graph must be loopless"
        for v in range(m):
            assert adj(u, v) == adj(v, u), "Graph must be symmetric"

    assert 1 <= n
    assert has_max_degree_at_most(m, adj, delta)
    assert all(sum(1 for u in range(m) if adj(v, u)) == 3 for v in range(m))
    assert is_indep_set(adj, A)
    assert len(A) == n - 1
    bound = ((n - 1) * delta) // 2
    assert bound == 4

    # Check Lemma 1: 4-element independent sets are exclusively M1 and M2
    indep4 = {
        frozenset(c) for c in combinations(range(m), 4)
        if is_indep_set(adj, frozenset(c))
    }
    assert indep4 == {M1, M2}, f"Unexpected 4-indep sets: {indep4}"

    # Check Lemma 2: Raw link equals {sigma <= W : M1 not<= sigma and M2 not<= sigma}
    I4 = indep_bounded_complex(m, adj, n)
    X = simplicial_link(I4, A)
    X_expected = {
        sigma for sigma in powerset(W)
        if not (M1 <= sigma) and not (M2 <= sigma)
    }
    assert X == X_expected
    assert len(X) == 113
    assert is_simplicial_complex(X)

    # Check Lemma 3: Card <= 6 and unique card-6 face OMEGA
    assert all(len(eta) <= 6 for eta in X)
    assert {eta for eta in X if len(eta) == 6} == {OMEGA}

    # Check Lemma 4: Z1, Z2 and ridge-partner property
    Z1 = {W - frozenset({p, y}) for p in P for y in (Q | {3})}
    Z2 = {W - frozenset({x, q}) for x in (P | {3}) for q in Q}
    assert len(Z1) == 12 and len(Z2) == 12
    assert Z1 <= X and Z2 <= X
    for Z in (Z1, Z2):
        for tau in Z:
            assert len(tau) == 5
            for v in tau:
                partners = [t2 for t2 in Z if t2 != tau and (tau - {v}) <= t2]
                assert len(partners) == 1

    # Check Lemma 5 & Theorem 1: Exhaustive BFS over ALL ElemDCollapse 4 transitions from X
    def phi(Y: set[frozenset[int]]) -> bool:
        return is_simplicial_complex(Y) and (Y <= X) and ((Z1 <= Y) or (Z2 <= Y))

    assert phi(X)
    start = frozenset(X)
    visited = {start}
    queue = deque([start])
    while queue:
        cur_frozen = queue.popleft()
        cur = set(cur_frozen)
        assert phi(cur), "Invariant Phi failed!"
        assert len(cur) > 0, "Empty complex reached under 4-collapse!"
        for sigma, tau, nxt in all_elem_d_collapses(bound, cur):
            assert is_free_face_in(cur, sigma, tau)
            assert phi(nxt), "ElemDCollapse 4 failed to preserve Phi!"
            nxt_frozen = frozenset(nxt)
            if nxt_frozen not in visited:
                visited.add(nxt_frozen)
                queue.append(nxt_frozen)

    assert frozenset() not in visited
    assert len(visited) == 17

    # Check exact 5-collapsibility (C(X) = 5)
    cur = set(X)
    steps_5 = 0
    while cur:
        moves = list(all_elem_d_collapses(5, cur))
        assert moves, "5-collapse unexpectedly stuck!"
        _, _, cur = moves[0]
        steps_5 += 1
    assert cur == set()

    # Check independent topological invariant: tilde_H_4(X; F_2) = F_2 != 0
    betti = reduced_betti_gf2(X, max_dim=5)
    assert betti == {-1: 0, 0: 0, 1: 0, 2: 0, 3: 0, 4: 1, 5: 0}, f"Unexpected Betti: {betti}"

    print(
        f"PASS: Verified m={m}, Delta={delta}, n={n}, |X|={len(X)}, "
        f"reachable_4_collapse_states={len(visited)} (void unreachable), "
        f"5-collapsible in {steps_5} steps => C(X) = 5 > {bound}, "
        f"tilde_beta_4(X; F_2) = {betti[4]}."
    )


if __name__ == "__main__":
    main()
