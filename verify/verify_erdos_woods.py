#!/usr/bin/env python3
"""Standalone stdlib verification for the Erdős–Woods effective-abc proof."""

import math


def prime_factors(n: int) -> frozenset[int]:
    """Return the set of distinct prime factors of n (empty for n <= 1)."""
    if n <= 1:
        return frozenset()
    factors = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.add(n)
    return frozenset(factors)


def radical(n: int) -> int:
    """Return the radical rad(n) = prod_{p | n} p (with rad(0) = rad(1) = 1)."""
    r = 1
    for p in prime_factors(n):
        r *= p
    return r


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def test_k2_pair_75_1215() -> None:
    """Exhaustively verify the classic k = 2 pair (75, 1215)."""
    x, y = 75, 1215
    assert 0 < x < y
    assert prime_factors(x) == frozenset({3, 5}) == prime_factors(y)
    assert prime_factors(x + 1) == frozenset({2, 19}) == prime_factors(y + 1)
    assert radical(x) == 15 == radical(y)
    assert radical(x + 1) == 38 == radical(y + 1)
    assert (y - x) % radical(y * (y + 1)) == 0

    primes_up_to_1216 = [p for p in range(2, 1217) if is_prime(p)]
    for i in range(2):
        for p in primes_up_to_1216:
            assert ((x + i) % p == 0) == ((y + i) % p == 0), (i, p)
    print(f"[PASS] (75, 1215) exhaustive prime-divisibility check ({len(primes_up_to_1216)} primes)")


def k2_family(r: int) -> tuple[int, int]:
    m = 1 << (r + 2)
    a = m - 2
    return a, m * a


def test_k2_pairs() -> None:
    """Verify k = 2 Erdős–Woods pairs and the infinite family f(r) for r = 0..30."""
    prev_x = 0
    for r in range(31):
        x, y = k2_family(r)
        assert 1 <= x < y
        assert x > prev_x, (r, x, prev_x)
        assert x > r, (r, x)
        assert x % 2 == 0
        assert y + 1 == (x + 1) ** 2
        prev_x = x

        pf_x0 = prime_factors(x)
        pf_y0 = prime_factors(y)
        pf_x1 = prime_factors(x + 1)
        pf_y1 = prime_factors(y + 1)
        assert pf_x0 == pf_y0, (r, x, y)
        assert pf_x1 == pf_y1, (r, x, y)
        assert radical(x) == radical(y), (r, x, y)
        assert radical(x + 1) == radical(y + 1), (r, x, y)

        # Analogous divisibility for k = 2: rad(y * (y + 1)) | (y - x)
        assert math.gcd(y, y + 1) == 1
        rad2 = 1
        for p in pf_y0 | pf_y1:
            rad2 *= p
        if r <= 12:
            assert rad2 == radical(y * (y + 1))
        assert (y - x) % rad2 == 0, (r, x, y, rad2, y - x)

    print("[PASS] k=2 infinite family f(r) verified for r=0..30 (31 pairs, up to 2^64)")


def test_zero_edge_cases() -> None:
    """Verify the x = 0 edge cases across prime-dvd, primeFactors, and radical formulations."""
    # primeFactors / radical: 0 and 1 collide at i = 0, resolved at i = 1.
    assert prime_factors(0) == frozenset() == prime_factors(1)
    assert radical(0) == 1 == radical(1)
    assert prime_factors(0 + 1) == frozenset() != frozenset({2}) == prime_factors(1 + 1)
    assert radical(0 + 1) == 1 != 2 == radical(1 + 1)

    # prime_dvd: for every y >= 1, any prime p > y separates x = 0 from y already at i = 0,
    # because p | 0 holds universally while p | y fails for p > y.
    for y in range(1, 500):
        primes_in_range = [p for p in range(y + 1, 2 * y + 1) if is_prime(p)]
        assert primes_in_range
        p = primes_in_range[0]
        assert (0 % p == 0) is True
        assert (y % p == 0) is False
        if y >= 2:
            assert len(prime_factors(y)) >= 1
            assert prime_factors(0) != prime_factors(y)

    print("[PASS] x=0 edge cases verified across prime_dvd, primeFactors, and radical (y=1..499)")


def test_k3_structural_identities() -> None:
    """Verify the abc identity and prime-factor invariance used in langevin_k3_bound."""
    for y in range(1, 300):
        a = y * (y + 2)
        b = 1
        c = (y + 1) ** 2
        assert a + b == c
        assert math.gcd(a, b) == 1
        assert prime_factors(a * b * c) == prime_factors(y * (y + 1) * (y + 2))
        assert radical(a * b * c) == radical(y * (y + 1) * (y + 2))

    # Confirm no Erdos-850 / k = 3 pairs exist in 0 <= x < y <= 250
    for x in range(0, 251):
        for y in range(x + 1, 251):
            if all(prime_factors(x + i) == prime_factors(y + i) for i in range(3)):
                raise AssertionError(f"Unexpected k=3 pair: {(x, y)}")
    print("[PASS] k=3 abc structural identities (y=1..299) and Erdos-850 nonexistence (0<=x<y<=250)")


def test_bertrand_contradiction() -> None:
    """Verify Bertrand's postulate witness and prime-divisibility contradiction."""
    for y in range(1, 500):
        primes_in_range = [p for p in range(y + 1, 2 * y + 1) if is_prime(p)]
        assert primes_in_range, f"No Bertrand prime for y={y}"
        p = primes_in_range[0]
        i = p - y
        assert 1 <= i <= y
        assert y + i == p
        assert prime_factors(y + i) == frozenset({p})
        # For any 0 < x < y, 0 < x + i < p so p cannot divide x + i
        for x in range(1, min(y, 100)):
            assert 0 < x + i < p
            assert (x + i) % p != 0
            assert prime_factors(x + i) != prime_factors(y + i)
    print("[PASS] Bertrand postulate witnesses and contradiction mechanism (y=1..499)")


def main() -> None:
    test_k2_pair_75_1215()
    test_k2_pairs()
    test_zero_edge_cases()
    test_k3_structural_identities()
    test_bertrand_contradiction()
    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
