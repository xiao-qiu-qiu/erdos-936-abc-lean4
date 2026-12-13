import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# Conditional Proof of Erdős Problem #936 (All Four Parts) from the Classical *abc* Conjecture

This file proves all four parts of Erdős Problem #936 — that `2^n + 1`, `2^n - 1`, `n! + 1`,
and `n! - 1` are powerful for only finitely many `n` — together with the finiteness of solutions
to Brocard's problem (`n! + 1 = m^2`, Erdős Problem #398), assuming the classical *abc* conjecture
in the exact Lean 4 formulation used in `openai/math` (`OAI.NumberTheory.ABC.abc`).

No custom axioms and no `sorry` are used; `ClassicalABC` is passed explicitly as a hypothesis.
-/

open Filter Nat Finset

namespace OAI.NumberTheory.ABC

/-- The radical of `n` is the product of the distinct prime factors of `n`.
Matches `OAI.NumberTheory.ABC.radical` in `openai/math`. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The classical *abc* conjecture, matching `OAI.NumberTheory.ABC.abc` in `openai/math`. -/
def ClassicalABC : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ |
      0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

end OAI.NumberTheory.ABC

namespace Erdos936

open OAI.NumberTheory.ABC

/-- A natural number `n` is `k`-full if `p^k ∣ n` for every prime factor `p` of `n`.
Matches `Nat.Full` in `google-deepmind/formal-conjectures`. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- A natural number is powerful (`2`-full) if `p^2 ∣ n` for every prime factor `p` of `n`.
Matches `Nat.Powerful` in `google-deepmind/formal-conjectures`. -/
abbrev Powerful : ℕ → Prop := Full 2

/-- The predicate that `a n` is powerful for only finitely many `n`.
Matches `Erdos936.EventuallyNotPowerful` in `google-deepmind/formal-conjectures`. -/
def EventuallyNotPowerful (a : ℕ → ℕ) : Prop :=
  atTop.Eventually (fun n => ¬ Powerful (a n))

/-! ## Elementary lemmas on `radical`, `Powerful`, `primorial`, and `factorial` -/

lemma nat_finset_prod_dvd_of_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)))
    (hdvd : ∀ x ∈ s, f x ∣ m) :
    (∏ x ∈ s, f x) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have h2 : (∏ x ∈ s, f x) ∣ m := by
      apply ih
      · intro x hx y hy hxy
        exact hcop (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hxy
      · intro x hx
        exact hdvd x (Finset.mem_insert_of_mem hx)
    have hcop_prod : Nat.Coprime (f a) (∏ x ∈ s, f x) := by
      have haux : ∀ t : Finset ℕ, (∀ x ∈ t, Nat.Coprime (f a) (f x)) →
          Nat.Coprime (f a) (∏ x ∈ t, f x) := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.prod_insert hb]
          exact (ht b (Finset.mem_insert_self b t)).mul_right
            (iht fun x hx => ht x (Finset.mem_insert_of_mem hx))
      apply haux s
      intro x hx
      have hne : a ≠ x := fun h => ha (h ▸ hx)
      exact hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hx) hne
    exact hcop_prod.mul_dvd_of_dvd_of_dvd h1 h2

lemma prime_dvd_factorial_iff {p n : ℕ} (hp : p.Prime) : p ∣ n ! ↔ p ≤ n := by
  constructor
  · intro hd
    induction n with
    | zero =>
      rw [Nat.factorial_zero] at hd
      have hle := Nat.le_of_dvd (by omega) hd
      have := hp.two_le; omega
    | succ n ih =>
      rw [Nat.factorial_succ] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact Nat.le_of_dvd (by omega) h1
      · have := ih h2; omega
  · intro hle
    exact Nat.dvd_factorial hp.pos hle

lemma radical_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma radical_mul_le (x y : ℕ) : radical (x * y) ≤ radical x * radical y := by
  by_cases hx : x = 0
  · subst hx
    simp only [zero_mul, radical, Nat.primeFactors_zero, Finset.prod_empty, one_mul]
    exact radical_pos y
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, radical, Nat.primeFactors_zero, Finset.prod_empty, mul_one]
    exact radical_pos x
  unfold radical
  rw [Nat.primeFactors_mul hx hy]
  have h1 : 1 ≤ (x.primeFactors ∩ y.primeFactors).prod id := by
    apply Finset.one_le_prod'
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_inter_left hp)).pos
  have h2 := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := id)
  calc
    (x.primeFactors ∪ y.primeFactors).prod id
        ≤ (x.primeFactors ∪ y.primeFactors).prod id *
          (x.primeFactors ∩ y.primeFactors).prod id := Nat.le_mul_of_pos_right _ h1
    _ = x.primeFactors.prod id * y.primeFactors.prod id := h2

lemma radical_two_pow_le (n : ℕ) : radical (2 ^ n) ≤ 2 := by
  rcases n with _ | n
  · simp [radical]
  · unfold radical
    rw [Nat.primeFactors_pow 2 (Nat.succ_ne_zero n), Nat.Prime.primeFactors Nat.prime_two]
    simp

lemma radical_sq_le_of_powerful {m : ℕ} (hm_pos : 0 < m) (hm : Powerful m) :
    radical m ^ 2 ≤ m := by
  unfold radical
  rw [← Finset.prod_pow]
  apply Nat.le_of_dvd hm_pos
  apply nat_finset_prod_dvd_of_coprime
  · intro p hp q hq hpq
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hp' hq').mpr hpq).pow 2 2
  · intro p hp
    exact hm p hp

/-- The primorial `n# = ∏_{p ≤ n, p prime} p`. -/
def primorial (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter Nat.Prime).prod id

lemma choose_two_mul_add_one_le (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have h := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h
    exact h
  have hsum :
      Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
        ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose (2 * m + 1) k) hsub
    rw [Finset.sum_pair (by omega)] at hle
    exact hle
  rw [Nat.sum_range_choose, hsym] at hsum
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    calc
      2 ^ (2 * m + 1) = 2 ^ (2 * m) * 2 := by rw [pow_succ]
      _ = (2 ^ 2) ^ m * 2 := by rw [pow_mul]
      _ = 2 * 4 ^ m := by norm_num; ring
  omega

/-- Erdős's 1932 elementary bound: the primorial of `n` is at most `4^n`. -/
lemma primorial_le_four_pow (n : ℕ) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | n'
    · decide
    · decide
    · decide
    · set N := n' + 3
      by_cases hEven : Even N
      · obtain ⟨m, hm⟩ := hEven
        have hnotprime : ¬ Nat.Prime N := by
          intro hp
          have h2dvd : 2 ∣ N := ⟨m, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
        have hEq : ((Finset.Icc 1 N).filter Nat.Prime) =
            ((Finset.Icc 1 (N - 1)).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have hpN : p = N := by omega
            subst hpN
            exact hnotprime hp
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        unfold primorial
        rw [hEq]
        have hIH := ih (N - 1) (by omega)
        unfold primorial at hIH
        calc
          ((Finset.Icc 1 (N - 1)).filter Nat.Prime).prod id
              ≤ 4 ^ (N - 1) := hIH
          _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
      · have hOdd : Odd N := Nat.not_even_iff_odd.mp hEven
        obtain ⟨m, hm⟩ := hOdd
        have hsplit : ((Finset.Icc 1 (2 * m + 1)).filter Nat.Prime) =
            ((Finset.Icc 1 (m + 1)).filter Nat.Prime) ∪
            ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hle : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint
            ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
          omega
        have hupper_le :
            ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime).prod id ≤
              Nat.choose (2 * m + 1) m := by
          apply Nat.le_of_dvd (Nat.choose_pos (by omega))
          apply nat_finset_prod_dvd_of_coprime
          · intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
            exact (Nat.coprime_primes hp.2 hq.2).mpr hpq
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp
            obtain ⟨⟨hp_lo, hp_hi⟩, hp_prime⟩ := hp
            have hfact : p ∣ (2 * m + 1)! := (prime_dvd_factorial_iff hp_prime).mpr hp_hi
            have hmul : Nat.choose (2 * m + 1) m * m ! * (m + 1)! = (2 * m + 1)! := by
              have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m) (by omega)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rw [hsub] at h
              exact h
            rw [← hmul] at hfact
            have hnd1 : ¬ p ∣ (m + 1)! := by
              rw [prime_dvd_factorial_iff hp_prime]; omega
            have hnd2 : ¬ p ∣ m ! := by
              rw [prime_dvd_factorial_iff hp_prime]; omega
            rcases hp_prime.dvd_mul.mp hfact with h12 | h3
            · rcases hp_prime.dvd_mul.mp h12 with h1 | h2
              · exact h1
              · exact absurd h2 hnd2
            · exact absurd h3 hnd1
        have hIH := ih (m + 1) (by omega)
        unfold primorial at hIH ⊢
        rw [hm, hsplit, Finset.prod_union hdisj]
        calc
          ((Finset.Icc 1 (m + 1)).filter Nat.Prime).prod id *
              ((Finset.Icc (m + 2) (2 * m + 1)).filter Nat.Prime).prod id
              ≤ 4 ^ (m + 1) * Nat.choose (2 * m + 1) m :=
                Nat.mul_le_mul hIH hupper_le
          _ ≤ 4 ^ (m + 1) * 4 ^ m :=
                Nat.mul_le_mul_left _ (choose_two_mul_add_one_le m)
          _ = 4 ^ (2 * m + 1) := by
                rw [← pow_add]
                congr 1
                omega

lemma radical_factorial_le (n : ℕ) : radical (n !) ≤ 4 ^ n := by
  have hsub : (n !).primeFactors ⊆ (Finset.Icc 1 n).filter Nat.Prime := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n ! := Nat.dvd_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.pos, (prime_dvd_factorial_iff hp_prime).mp hp_dvd⟩, hp_prime⟩
  calc
    radical (n !) = (n !).primeFactors.prod id := rfl
    _ ≤ ((Finset.Icc 1 n).filter Nat.Prime).prod id := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      simp only [Finset.mem_filter] at hp
      exact hp.2.pos
    _ = primorial n := rfl
    _ ≤ 4 ^ n := primorial_le_four_pow n

lemma pow_le_factorial_add (M k : ℕ) : M ^ k ≤ (M + k)! := by
  induction k with
  | zero =>
    simpa using Nat.succ_le_of_lt (Nat.factorial_pos M)
  | succ k ih =>
    rw [pow_succ, Nat.add_succ, Nat.factorial_succ, mul_comm (M ^ k) M]
    exact Nat.mul_le_mul (by omega) ih

lemma pow_4096_lt_factorial {n : ℕ} (hn : 13 * 8192 + 1 ≤ n) : 4096 ^ n < n ! := by
  set M := 8192 with hM
  set k := n - M with hk
  have hn_eq : M + k = n := by omega
  have h1 : M ^ k ≤ n ! := by
    rw [← hn_eq]
    exact pow_le_factorial_add M k
  have h2 : M ^ k = 2 ^ k * 4096 ^ k := by
    have hM2 : M = 2 * 4096 := by norm_num [hM]
    rw [hM2, mul_pow]
  have h3 : 4096 ^ M < 2 ^ k := by
    have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
    rw [h4096, ← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h4 : 4096 ^ n = 4096 ^ M * 4096 ^ k := by
    rw [← pow_add, hn_eq]
  rw [h4]
  calc
    4096 ^ M * 4096 ^ k < 2 ^ k * 4096 ^ k :=
      Nat.mul_lt_mul_of_pos_right h3 (by positivity)
    _ = M ^ k := h2.symm
    _ ≤ n ! := h1

lemma factorial_inj_of_ge_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m ! = n !) : m = n := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : m ! < n ! := Nat.factorial_lt (by omega) |>.mpr hlt
    omega
  · have hgt' : n ! < m ! := Nat.factorial_lt (by omega) |>.mpr hgt
    omega

lemma rpow_three_halves_lt_of_pow_six_lt_pow_four {r c : ℕ} (h : r ^ 6 < c ^ 4) :
    (r : ℝ) ^ (1 + (1 / 2 : ℝ)) < (c : ℝ) := by
  have hexp : (1 : ℝ) + (1 / 2 : ℝ) = (3 : ℝ) / 2 := by norm_num
  rw [hexp]
  have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hc_nonneg : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hpow4 : ((r : ℝ) ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) < (c : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((r : ℝ) ^ ((3 : ℝ) / 2)) 4, ← Real.rpow_mul hr_nonneg]
    have h32 : ((3 : ℝ) / 2) * (4 : ℕ) = (6 : ℕ) := by norm_num
    rw [h32, Real.rpow_natCast]
    exact_mod_cast h
  exact lt_of_pow_lt_pow_left₀ 4 hc_nonneg hpow4

lemma pairwise_coprime_triple {x : ℕ} :
    ({1, x, x + 1} : Set ℕ).Pairwise Nat.Coprime := by
  intro u hu v hv huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_right _
  · exact absurd rfl huv
  · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  · exact Nat.coprime_one_right _
  · exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  · exact absurd rfl huv

lemma eventually_not_of_finite {P : ℕ → Prop} (h : {n : ℕ | P n}.Finite) :
    atTop.Eventually (fun n => ¬ P n) := by
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := h.bddAbove
  refine ⟨N + 1, fun n hn hP => ?_⟩
  have hle : n ≤ N := hN hP
  omega

/-! ## All four parts of Erdős Problem #936 under `ClassicalABC` -/

/-- Erdős #936, Part 1: `2^n + 1` is powerful for only finitely many `n` (under `ClassicalABC`). -/
theorem erdos_936_two_pow_add_one (hABC : ClassicalABC) :
    EventuallyNotPowerful (2 ^ · + 1) := by
  apply eventually_not_of_finite
  have hS := hABC (1 / 2) (by norm_num)
  let f : ℕ → ℕ × ℕ × ℕ := fun n => (1, 2 ^ n, 2 ^ n + 1)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hpow : 2 ^ m = 2 ^ n := (Prod.mk.inj (Prod.mk.inj hmn).2).1
    exact Nat.pow_right_injective (by norm_num) hpow
  have hTail : {n : ℕ | 6 ≤ n ∧ Powerful (2 ^ n + 1)}.Finite := by
    apply Set.Finite.of_finite_image _ hf_inj.injOn
    apply hS.subset
    rintro _ ⟨n, ⟨hn, hpow⟩, rfl⟩
    have hc_pos : 0 < 2 ^ n + 1 := by positivity
    have hrad_le : radical (1 * 2 ^ n * (2 ^ n + 1)) ≤ 2 * radical (2 ^ n + 1) := by
      rw [one_mul]
      calc
        radical (2 ^ n * (2 ^ n + 1))
            ≤ radical (2 ^ n) * radical (2 ^ n + 1) := radical_mul_le _ _
        _ ≤ 2 * radical (2 ^ n + 1) := Nat.mul_le_mul_right _ (radical_two_pow_le n)
    have hrad_sq : radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 2 ≤ 4 * (2 ^ n + 1) := by
      calc
        radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 2
            ≤ (2 * radical (2 ^ n + 1)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = 4 * radical (2 ^ n + 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n + 1) := Nat.mul_le_mul_left 4 (radical_sq_le_of_powerful hc_pos hpow)
    have hrad6 : radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 6 < (2 ^ n + 1) ^ 4 := by
      have h64 : 64 < 2 ^ n + 1 := by
        have h26 : 64 ≤ 2 ^ n := by
          calc (64 : ℕ) = 2 ^ 6 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
        omega
      calc
        radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 6
            = (radical (1 * 2 ^ n * (2 ^ n + 1)) ^ 2) ^ 3 := by ring
        _ ≤ (4 * (2 ^ n + 1)) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
        _ = 64 * (2 ^ n + 1) ^ 3 := by ring
        _ < (2 ^ n + 1) * (2 ^ n + 1) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right h64 (by positivity)
        _ = (2 ^ n + 1) ^ 4 := by ring
    exact ⟨by norm_num, by positivity, hc_pos, pairwise_coprime_triple (x := 2 ^ n),
      by omega, rpow_three_halves_lt_of_pow_six_lt_pow_four hrad6⟩
  have hHead : {n : ℕ | n < 6}.Finite := Set.finite_lt_nat 6
  apply (hHead.union hTail).subset
  intro n hn
  by_cases h6 : n < 6
  · exact Or.inl h6
  · exact Or.inr ⟨by omega, hn⟩

/-- Erdős #936, Part 2: `2^n - 1` is powerful for only finitely many `n` (under `ClassicalABC`). -/
theorem erdos_936_two_pow_sub_one (hABC : ClassicalABC) :
    EventuallyNotPowerful (2 ^ · - 1) := by
  apply eventually_not_of_finite
  have hS := hABC (1 / 2) (by norm_num)
  let f : ℕ → ℕ × ℕ × ℕ := fun n => (1, 2 ^ n - 1, 2 ^ n)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hpow : 2 ^ m = 2 ^ n := (Prod.mk.inj (Prod.mk.inj hmn).2).2
    exact Nat.pow_right_injective (by norm_num) hpow
  have hTail : {n : ℕ | 7 ≤ n ∧ Powerful (2 ^ n - 1)}.Finite := by
    apply Set.Finite.of_finite_image _ hf_inj.injOn
    apply hS.subset
    rintro _ ⟨n, ⟨hn, hpow⟩, rfl⟩
    have h2n_ge : 128 ≤ 2 ^ n := by
      calc (128 : ℕ) = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have hb_pos : 0 < 2 ^ n - 1 := by omega
    have hadd : 1 + (2 ^ n - 1) = 2 ^ n := by omega
    have hcop : ({1, 2 ^ n - 1, 2 ^ n} : Set ℕ).Pairwise Nat.Coprime := by
      have h := pairwise_coprime_triple (x := 2 ^ n - 1)
      have heq : 2 ^ n - 1 + 1 = 2 ^ n := by omega
      rwa [heq] at h
    have hrad_le : radical (1 * (2 ^ n - 1) * 2 ^ n) ≤ 2 * radical (2 ^ n - 1) := by
      rw [one_mul, mul_comm (2 ^ n - 1) (2 ^ n)]
      calc
        radical (2 ^ n * (2 ^ n - 1))
            ≤ radical (2 ^ n) * radical (2 ^ n - 1) := radical_mul_le _ _
        _ ≤ 2 * radical (2 ^ n - 1) := Nat.mul_le_mul_right _ (radical_two_pow_le n)
    have hrad_sq : radical (1 * (2 ^ n - 1) * 2 ^ n) ^ 2 ≤ 4 * 2 ^ n := by
      calc
        radical (1 * (2 ^ n - 1) * 2 ^ n) ^ 2
            ≤ (2 * radical (2 ^ n - 1)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = 4 * radical (2 ^ n - 1) ^ 2 := by ring
        _ ≤ 4 * (2 ^ n - 1) := Nat.mul_le_mul_left 4 (radical_sq_le_of_powerful hb_pos hpow)
        _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
    have hrad6 : radical (1 * (2 ^ n - 1) * 2 ^ n) ^ 6 < (2 ^ n) ^ 4 := by
      have h64 : 64 < 2 ^ n := by omega
      calc
        radical (1 * (2 ^ n - 1) * 2 ^ n) ^ 6
            = (radical (1 * (2 ^ n - 1) * 2 ^ n) ^ 2) ^ 3 := by ring
        _ ≤ (4 * 2 ^ n) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
        _ = 64 * (2 ^ n) ^ 3 := by ring
        _ < 2 ^ n * (2 ^ n) ^ 3 := Nat.mul_lt_mul_of_pos_right h64 (by positivity)
        _ = (2 ^ n) ^ 4 := by ring
    exact ⟨by norm_num, hb_pos, by positivity, hcop, hadd,
      rpow_three_halves_lt_of_pow_six_lt_pow_four hrad6⟩
  have hHead : {n : ℕ | n < 7}.Finite := Set.finite_lt_nat 7
  apply (hHead.union hTail).subset
  intro n hn
  by_cases h7 : n < 7
  · exact Or.inl h7
  · exact Or.inr ⟨by omega, hn⟩

/-- Erdős #936, Part 3: `n! + 1` is powerful for only finitely many `n` (under `ClassicalABC`). -/
theorem erdos_936_factorial_add_one (hABC : ClassicalABC) :
    EventuallyNotPowerful (·! + 1) := by
  apply eventually_not_of_finite
  have hS := hABC (1 / 2) (by norm_num)
  let N0 : ℕ := 13 * 8192 + 1
  let f : ℕ → ℕ × ℕ × ℕ := fun n => (1, n !, n ! + 1)
  have hf_injOn : Set.InjOn f {n : ℕ | N0 ≤ n ∧ Powerful (n ! + 1)} := by
    intro m hm n hn hmn
    have hfact : m ! = n ! := (Prod.mk.inj (Prod.mk.inj hmn).2).1
    exact factorial_inj_of_ge_one (by have := hm.1; omega) (by have := hn.1; omega) hfact
  have hTail : {n : ℕ | N0 ≤ n ∧ Powerful (n ! + 1)}.Finite := by
    apply Set.Finite.of_finite_image _ hf_injOn
    apply hS.subset
    rintro _ ⟨n, ⟨hn, hpow⟩, rfl⟩
    have hc_pos : 0 < n ! + 1 := by positivity
    have hrad_le : radical (1 * n ! * (n ! + 1)) ≤ 4 ^ n * radical (n ! + 1) := by
      rw [one_mul]
      calc
        radical (n ! * (n ! + 1))
            ≤ radical (n !) * radical (n ! + 1) := radical_mul_le _ _
        _ ≤ 4 ^ n * radical (n ! + 1) := Nat.mul_le_mul_right _ (radical_factorial_le n)
    have hrad_sq : radical (1 * n ! * (n ! + 1)) ^ 2 ≤ 16 ^ n * (n ! + 1) := by
      calc
        radical (1 * n ! * (n ! + 1)) ^ 2
            ≤ (4 ^ n * radical (n ! + 1)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = (4 ^ 2) ^ n * radical (n ! + 1) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        _ = 16 ^ n * radical (n ! + 1) ^ 2 := by norm_num
        _ ≤ 16 ^ n * (n ! + 1) := Nat.mul_le_mul_left _ (radical_sq_le_of_powerful hc_pos hpow)
    have hrad6 : radical (1 * n ! * (n ! + 1)) ^ 6 < (n ! + 1) ^ 4 := by
      have hlt : 4096 ^ n < n ! + 1 := lt_trans (pow_4096_lt_factorial hn) (Nat.lt_succ_self _)
      calc
        radical (1 * n ! * (n ! + 1)) ^ 6
            = (radical (1 * n ! * (n ! + 1)) ^ 2) ^ 3 := by ring
        _ ≤ (16 ^ n * (n ! + 1)) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
        _ = (16 ^ 3) ^ n * (n ! + 1) ^ 3 := by
              rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
        _ = 4096 ^ n * (n ! + 1) ^ 3 := by norm_num
        _ < (n ! + 1) * (n ! + 1) ^ 3 := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
        _ = (n ! + 1) ^ 4 := by ring
    exact ⟨by norm_num, Nat.factorial_pos n, hc_pos, pairwise_coprime_triple (x := n !),
      by omega, rpow_three_halves_lt_of_pow_six_lt_pow_four hrad6⟩
  have hHead : {n : ℕ | n < N0}.Finite := Set.finite_lt_nat N0
  apply (hHead.union hTail).subset
  intro n hn
  by_cases hlt : n < N0
  · exact Or.inl hlt
  · exact Or.inr ⟨by omega, hn⟩

/-- Erdős #936, Part 4: `n! - 1` is powerful for only finitely many `n` (under `ClassicalABC`). -/
theorem erdos_936_factorial_sub_one (hABC : ClassicalABC) :
    EventuallyNotPowerful (fun n => (n !) - 1) := by
  apply eventually_not_of_finite
  have hS := hABC (1 / 2) (by norm_num)
  let N0 : ℕ := 13 * 8192 + 1
  let f : ℕ → ℕ × ℕ × ℕ := fun n => (1, (n !) - 1, n !)
  have hf_injOn : Set.InjOn f {n : ℕ | N0 ≤ n ∧ Powerful ((n !) - 1)} := by
    intro m hm n hn hmn
    have hfact : m ! = n ! := (Prod.mk.inj (Prod.mk.inj hmn).2).2
    exact factorial_inj_of_ge_one (by have := hm.1; omega) (by have := hn.1; omega) hfact
  have hTail : {n : ℕ | N0 ≤ n ∧ Powerful ((n !) - 1)}.Finite := by
    apply Set.Finite.of_finite_image _ hf_injOn
    apply hS.subset
    rintro _ ⟨n, ⟨hn, hpow⟩, rfl⟩
    have hlt4096 : 4096 ^ n < n ! := pow_4096_lt_factorial hn
    have hfact_ge : 2 ≤ n ! := by
      have : 2 ≤ 4096 ^ n := by
        calc (2 : ℕ) ≤ 4096 ^ 1 := by norm_num
        _ ≤ 4096 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hb_pos : 0 < (n !) - 1 := by omega
    have hadd : 1 + ((n !) - 1) = n ! := by omega
    have hcop : ({1, (n !) - 1, n !} : Set ℕ).Pairwise Nat.Coprime := by
      have h := pairwise_coprime_triple (x := (n !) - 1)
      have heq : (n !) - 1 + 1 = n ! := by omega
      rwa [heq] at h
    have hrad_le : radical (1 * ((n !) - 1) * n !) ≤ 4 ^ n * radical ((n !) - 1) := by
      rw [one_mul, mul_comm ((n !) - 1) (n !)]
      calc
        radical (n ! * ((n !) - 1))
            ≤ radical (n !) * radical ((n !) - 1) := radical_mul_le _ _
        _ ≤ 4 ^ n * radical ((n !) - 1) := Nat.mul_le_mul_right _ (radical_factorial_le n)
    have hrad_sq : radical (1 * ((n !) - 1) * n !) ^ 2 ≤ 16 ^ n * n ! := by
      calc
        radical (1 * ((n !) - 1) * n !) ^ 2
            ≤ (4 ^ n * radical ((n !) - 1)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = (4 ^ 2) ^ n * radical ((n !) - 1) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        _ = 16 ^ n * radical ((n !) - 1) ^ 2 := by norm_num
        _ ≤ 16 ^ n * ((n !) - 1) := Nat.mul_le_mul_left _ (radical_sq_le_of_powerful hb_pos hpow)
        _ ≤ 16 ^ n * n ! := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hrad6 : radical (1 * ((n !) - 1) * n !) ^ 6 < (n !) ^ 4 := by
      calc
        radical (1 * ((n !) - 1) * n !) ^ 6
            = (radical (1 * ((n !) - 1) * n !) ^ 2) ^ 3 := by ring
        _ ≤ (16 ^ n * n !) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
        _ = (16 ^ 3) ^ n * (n !) ^ 3 := by
              rw [mul_pow, ← pow_mul, mul_comm n 3, pow_mul]
        _ = 4096 ^ n * (n !) ^ 3 := by norm_num
        _ < n ! * (n !) ^ 3 := Nat.mul_lt_mul_of_pos_right hlt4096 (by positivity)
        _ = (n !) ^ 4 := by ring
    exact ⟨by norm_num, hb_pos, Nat.factorial_pos n, hcop, hadd,
      rpow_three_halves_lt_of_pow_six_lt_pow_four hrad6⟩
  have hHead : {n : ℕ | n < N0}.Finite := Set.finite_lt_nat N0
  apply (hHead.union hTail).subset
  intro n hn
  by_cases hlt : n < N0
  · exact Or.inl hlt
  · exact Or.inr ⟨by omega, hn⟩

/-- Bonus corollary (Brocard's problem / Erdős #398 finiteness):
`n! + 1 = m^2` has only finitely many solutions (under `ClassicalABC`). -/
theorem erdos_398_brocard_finite (hABC : ClassicalABC) :
    {n : ℕ | ∃ m : ℕ, n ! + 1 = m ^ 2}.Finite := by
  have hev := erdos_936_factorial_add_one hABC
  rw [EventuallyNotPowerful, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  apply (Set.finite_lt_nat N).subset
  intro n ⟨m, hm⟩
  by_contra hlt
  have hge : N ≤ n := le_of_not_gt hlt
  apply hN n hge
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ m ^ 2 := hm ▸ Nat.dvd_of_mem_primeFactors hp
  have hp_m : p ∣ m := hp_prime.dvd_of_dvd_pow hp_dvd
  rw [hm]
  exact pow_dvd_pow_of_dvd hp_m 2

/-! ## Definition sanity checks (guarding against vacuous definitions) -/

example : primorial 5 = 30 := by decide

example : Powerful (2 ^ 3 + 1) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ 3 ^ 2 := by simpa using Nat.dvd_of_mem_primeFactors hp
  have h3 : p ∣ 3 := hp_prime.dvd_of_dvd_pow hp_dvd
  have hpeq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3
  subst hpeq
  norm_num

example : ¬ Powerful (2 ^ 4 + 1) := by
  intro h
  have h17 : Nat.Prime 17 := by decide
  have hmem : 17 ∈ (2 ^ 4 + 1).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨h17, by norm_num, by norm_num⟩
  have hsq : 17 ^ 2 ∣ 17 := by simpa using h 17 hmem
  have hle : 17 ^ 2 ≤ 17 := Nat.le_of_dvd (by norm_num) hsq
  omega

#print axioms erdos_936_two_pow_add_one
#print axioms erdos_936_two_pow_sub_one
#print axioms erdos_936_factorial_add_one
#print axioms erdos_936_factorial_sub_one
#print axioms erdos_398_brocard_finite

end Erdos936
