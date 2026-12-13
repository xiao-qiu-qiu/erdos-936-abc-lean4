"""Numerical sanity exploration for Erdős Problem #936:
Check small n for powerful values of 2^n + 1, 2^n - 1, n! + 1, n! - 1,
and inspect the radical/ABC ratios."""

import math


def factorize(n: int) -> dict[int, int]:
    """Trial division + Pollard rho style factorization for moderate ints."""
    factors: dict[int, int] = {}
    if n <= 1:
        return factors
    d = 2
    while d * d <= n and d <= 10**6:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        # Check if remaining n is prime or square via isqrt / Miller-Rabin
        r = math.isqrt(n)
        if r * r == n:
            sub = factorize(r)
            for p, e in sub.items():
                factors[p] = factors.get(p, 0) + 2 * e
        else:
            factors[n] = factors.get(n, 0) + 1
    return factors


def is_probably_prime(n: int) -> bool:
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def is_powerful_exact(n: int) -> tuple[bool, str]:
    """Check if n is powerful (for all p | n, p^2 | n). Returns (result, status)."""
    if n <= 1:
        return True, "trivial"
    m = n
    d = 2
    while d * d <= m and d <= 200_000:
        if m % d == 0:
            e = 0
            while m % d == 0:
                m //= d
                e += 1
            if e == 1:
                return False, f"simple factor {d}"
        d += 1 if d == 2 else 2
    if m == 1:
        return True, "factored"
    if is_probably_prime(m):
        return False, "prime cofactor"
    r = math.isqrt(m)
    if r * r == m:
        return True, "square cofactor"
    return False, f"unfactored composite cofactor ({m.bit_length()} bits)"


def main():
    print("=== 2^n + 1 (0 <= n <= 60) ===")
    p_hits = []
    for n in range(0, 61):
        val = (1 << n) + 1
        ok, why = is_powerful_exact(val)
        if ok:
            p_hits.append((n, val, why))
    print("Powerful hits:", p_hits)

    print("\n=== 2^n - 1 (1 <= n <= 60) ===")
    m_hits = []
    for n in range(1, 61):
        val = (1 << n) - 1
        ok, why = is_powerful_exact(val)
        if ok:
            m_hits.append((n, val, why))
    print("Powerful hits:", m_hits)

    print("\n=== n! + 1 (0 <= n <= 40) ===")
    fp_hits = []
    for n in range(0, 41):
        val = math.factorial(n) + 1
        ok, why = is_powerful_exact(val)
        if ok:
            fp_hits.append((n, val, why))
    print("Powerful hits:", fp_hits)

    print("\n=== n! - 1 (1 <= n <= 40) ===")
    fm_hits = []
    for n in range(1, 41):
        val = math.factorial(n) - 1
        ok, why = is_powerful_exact(val)
        if ok:
            fm_hits.append((n, val, why))
    print("Powerful hits:", fm_hits)


if __name__ == "__main__":
    main()
