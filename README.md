# Erdős Problem #936 — Lean 4 Conditional Proof from the Classical *abc* Conjecture

[![Lean 4 Verification CI](https://github.com/xiao-qiu-qiu/erdos-936-abc-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/xiao-qiu-qiu/erdos-936-abc-lean4/actions/workflows/ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](https://lean-lang.org/)
[![License](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

> **Authors**: [xiao-qiu-qiu](https://github.com/xiao-qiu-qiu) & **Gemini 4 Neon**

Complete, machine-checked Lean 4 (`v4.33.1`) proofs of **all four parts** of [Erdős Problem #936](https://www.erdosproblems.com/936) — together with the finiteness of solutions to Brocard's problem ($n! + 1 = m^2$, [Erdős Problem #398](https://www.erdosproblems.com/398)) — **conditional on the classical *abc* conjecture**, matching the exact Lean 4 interface of [`openai/math`](https://github.com/openai/math) (`OAI.NumberTheory.ABC.abc`, released December 12, 2026) and [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/936.lean`).

---

## Scope & Transparency / 声明与范围

- **Conditional theorem, zero custom axioms**: Mathematically, deriving finiteness of powerful values of $2^n \pm 1$ and $n! \pm 1$ (and Brocard's problem finiteness) from the *abc* conjecture is a well-known conditional argument (e.g., Overholt 1993). Here, `ClassicalABC` is passed **explicitly as a hypothesis** (no `axiom` declarations, no `sorry`).
- **Two independently verified Lean 4 artifacts**:
  1. **`Erdos936.lean`** (Mathlib `v4.33.1`): Uses the exact `OAI.NumberTheory.ABC.abc` statement (with $\varepsilon : \mathbb{R}$, $\operatorname{rad}(abc)^{1+\varepsilon} < c$, `Set.Finite`) and the exact `Nat.Full` / `Nat.Powerful` / `Filter.atTop.Eventually` definitions from `formal-conjectures`.
  2. **`Erdos936Standalone.lean`** (Zero external dependencies, pure Lean 4 `Init`): Compiles in ~1–2 seconds with no Mathlib required, using the algebraically equivalent $\varepsilon = 1/2$ integer form $\operatorname{rad}(abc)^6 < c^4$, including a from-scratch proof of Erdős's 1932 primorial bound $n\# \le 4^n$.
- Both modules pass `lake build`, `#print axioms` audit (`[propext, Classical.choice, Quot.sound]` only), and independent kernel replay via **`leanchecker`**.

---

## Verified Theorems / 已验证定理

| Theorem | Statement | Verified (`Erdos936.lean`) | Verified (`Erdos936Standalone.lean`) |
| :--- | :--- | :---: | :---: |
| `erdos_936_two_pow_add_one` | $2^n + 1$ is powerful for only finitely many $n$ | ✅ `leanchecker` | ✅ `leanchecker` |
| `erdos_936_two_pow_sub_one` | $2^n - 1$ is powerful for only finitely many $n$ | ✅ `leanchecker` | ✅ `leanchecker` |
| `erdos_936_factorial_add_one` | $n! + 1$ is powerful for only finitely many $n$ | ✅ `leanchecker` | ✅ `leanchecker` |
| `erdos_936_factorial_sub_one` | $n! - 1$ is powerful for only finitely many $n$ | ✅ `leanchecker` | ✅ `leanchecker` |
| `erdos_398_brocard_finite` | $n! + 1 = m^2$ has only finitely many solutions | ✅ `leanchecker` | ✅ `leanchecker` |

---

## Proof Overview / 证明思路

1. **Powerful radical bound**: For any positive powerful integer $m$ ($p \mid m \implies p^2 \mid m$), distinct prime squares $p^2$ are pairwise coprime and divide $m$, hence $\operatorname{rad}(m)^2 \mid m$ and $\operatorname{rad}(m)^2 \le m$.
2. **Eliminating fractional exponents via $\varepsilon = 1/2$**: For any coprime positive triple $a + b = c$, $\operatorname{rad}(abc)^{3/2} < c \iff \operatorname{rad}(abc)^6 < c^4$.
3. **Exponential cases ($2^n \pm 1$)**: Applying `ClassicalABC` at $\varepsilon = 1/2$ to $(1, 2^n, 2^n + 1)$ or $(1, 2^n - 1, 2^n)$ with $\operatorname{rad}(2^n) \le 2$ gives $\operatorname{rad}(abc)^6 \le 64 c^3 < c^4$ whenever $c > 64$, placing all large hits inside the finite exceptional set of `ClassicalABC (1/2)`.
4. **Factorial cases ($n! \pm 1$)**: We formalize Erdős's 1932 elementary primorial bound $n\# \le 4^n$ via strong induction and $\binom{2m+1}{m} \le 4^m$, giving $\operatorname{rad}(n!) \le 4^n$. Applying `ClassicalABC` at $\varepsilon = 1/2$ to $(1, n!, n! + 1)$ or $(1, n! - 1, n!)$ yields $\operatorname{rad}(abc)^6 \le 4096^n c^3 < c^4$ whenever $n \ge 13 \cdot 8192 + 1$ (proved elementarily without Stirling's formula).
5. **Brocard finiteness (#398)**: Immediate corollary of `erdos_936_factorial_add_one`, since every perfect square $m^2$ is powerful.

---

## Quick Verification / 本地复现

### Option 1: Zero-dependency standalone check (~2 seconds)
```bash
mkdir -p build
lean -o build/Erdos936Standalone.olean Erdos936Standalone.lean
LEAN_PATH=build leanchecker Erdos936Standalone
```

### Option 2: Full Mathlib build & kernel replay
```bash
lake exe cache get Mathlib.Data.Nat.PrimeFin Mathlib.Data.Nat.Factorial.Basic \
  Mathlib.Data.Nat.Choose.Sum Mathlib.Analysis.SpecialFunctions.Pow.Real \
  Mathlib.Order.Filter.AtTopBot.Basic Mathlib.Data.Set.Finite.Basic \
  Mathlib.Algebra.Ring.Parity
lake build Erdos936 Erdos936Standalone
lake env leanchecker Erdos936
lake env leanchecker Erdos936Standalone
```

### Numerical Exploration
```bash
python3 explore_936.py
```
Small-range search confirms the only powerful values found in tested ranges are:
- $2^n + 1$ ($0 \le n \le 60$): $n = 3$ ($9 = 3^2$)
- $2^n - 1$ ($1 \le n \le 60$): $n = 1$ ($1$, trivial)
- $n! + 1$ ($0 \le n \le 40$): $n \in \{4, 5, 7\}$ (the three known Brocard solutions $25, 121, 5041$)
- $n! - 1$ ($1 \le n \le 40$): $n \in \{1, 2\}$ ($0, 1$, trivial)

---

## Credits / 署名

- **Author & Maintainer**: [xiao-qiu-qiu](https://github.com/xiao-qiu-qiu)
- **AI Co-Author (Formalization, Proof Engineering & Verification)**: **Gemini 4 Neon**
- Problem statements follow [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/936.lean`) and [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems); the *abc* hypothesis signature matches [`openai/math`](https://github.com/openai/math) (`lean/ComparatorChallenges/ClassicalABC.lean`).
