/-!
# Zero-Dependency Lean 4 Proof of Erdős Problem #936 (All Four Parts) from Classical *abc*

This standalone file uses **zero external dependencies** (only Lean 4 core `Init`),
**zero custom axioms**, and **zero `sorry`**.

Assuming the `ε = 1/2` instance of the classical *abc* conjecture (`ClassicalABC_Half`,
which is algebraically equivalent to `rad(abc)^(3/2) < c` having finitely many coprime
positive integer solutions `a + b = c`, matching `OAI.NumberTheory.ABC.abc (1/2)`),
we prove all four parts of Erdős Problem #936 plus finiteness of Brocard's problem (#398):

1. `erdos_936_two_pow_add_one`: `2^n + 1` is powerful for only finitely many `n`.
2. `erdos_936_two_pow_sub_one`: `2^n - 1` is powerful for only finitely many `n`.
3. `erdos_936_factorial_add_one`: `n! + 1` is powerful for only finitely many `n`.
4. `erdos_936_factorial_sub_one`: `n! - 1` is powerful for only finitely many `n`.
5. `erdos_398_brocard_finite`: `n! + 1 = m^2` has only finitely many solutions.
-/

namespace Erdos936Standalone

/-! ## Core definitions -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false
  else (List.range p).all fun d => decide (d < 2) || decide (p % d ≠ 0)

def listProd : List Nat → Nat
  | [] => 1
  | a :: l => a * listProd l

def primeFactorsList (n : Nat) : List Nat :=
  if n == 0 then []
  else (List.range (n + 1)).filter fun p => isPrimeB p && decide (n % p = 0)

/-- Radical `rad(n)`: product of the distinct prime factors of `n`. -/
def radical (n : Nat) : Nat :=
  listProd (primeFactorsList n)

/-- A natural number `n` is powerful (`2`-full) if `p^2 ∣ n` for every prime `p ∣ n`. -/
def Powerful (n : Nat) : Prop :=
  ∀ p, IsPrime p → p ∣ n → p * p ∣ n

/-- `a n` is powerful for only finitely many `n`. -/
def EventuallyNotPowerful (a : Nat → Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → ¬ Powerful (a n)

/-- Factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Binomial coefficient `C(n, k)`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- The `ε = 1/2` instance of the classical *abc* conjecture (`OAI.NumberTheory.ABC.abc (1/2)`):
only finitely many pairwise-coprime positive triples `a + b = c` satisfy `rad(abc)^6 < c^4`
(equivalently `rad(abc)^(3/2) < c`), i.e., `c` is bounded on all such triples. -/
def ClassicalABC_Half : Prop :=
  ∃ B : Nat, ∀ a b c : Nat,
    0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
    a + b = c →
    radical (a * b * c) ^ 6 < c ^ 4 →
    c ≤ B

/-! ## Basic arithmetic & primality lemmas -/

theorem isPrimeB_eq_true {p : Nat} : isPrimeB p = true ↔ IsPrime p := by
  unfold isPrimeB IsPrime
  by_cases h2 : p < 2
  · simp [h2]; omega
  · simp only [h2, ↓reduceIte, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      refine ⟨by omega, fun d hd => ?_⟩
      by_cases hd0 : d = 0
      · subst hd0; rcases hd with ⟨k, hk⟩; simp at hk; omega
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      by_cases hdp : d = p
      · exact Or.inr hdp
      have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
      have hd_lt : d < p := by omega
      rcases h d hd_lt with hlt | hne
      · omega
      · exact absurd (Nat.dvd_iff_mod_eq_zero.mp hd) hne
    · rintro ⟨_, hdiv⟩ d hd
      by_cases hlt : d < 2
      · exact Or.inl hlt
      · right
        intro hmod
        have hdvd : d ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hmod
        rcases hdiv d hdvd with h1 | hp <;> omega

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  by_cases h0 : d = 0
  · subst h0; rcases hd with ⟨k, hk⟩; simp at hk
  omega

theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a

theorem isPrime_coprime_of_ne {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  apply isPrime_coprime_of_not_dvd hp
  intro hd
  rcases hq.2 p hd with h1 | h2
  · exact absurd h1 (by have := hp.1; omega)
  · exact hne h2

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((isPrime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left h)

theorem isPrime_dvd_pow {p a k : Nat} (hp : IsPrime p) (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) h
    have := hp.1; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h1 | h2
    · exact ih h1
    · exact h2

theorem mem_primeFactorsList {n p : Nat} :
    p ∈ primeFactorsList n ↔ n ≠ 0 ∧ IsPrime p ∧ p ∣ n := by
  unfold primeFactorsList
  by_cases hn : n = 0
  · simp [hn]
  · simp only [beq_iff_eq, hn, ↓reduceIte, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, isPrimeB_eq_true]
    constructor
    · rintro ⟨_, hp, hmod⟩
      exact ⟨hn, hp, Nat.dvd_iff_mod_eq_zero.mpr hmod⟩
    · rintro ⟨_, hp, hdvd⟩
      have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
      exact ⟨by omega, hp, Nat.dvd_iff_mod_eq_zero.mp hdvd⟩

theorem nodup_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_range] at ha
    simp only [List.mem_singleton] at hb
    omega

theorem primeFactorsList_nodup (n : Nat) : (primeFactorsList n).Nodup := by
  unfold primeFactorsList
  by_cases hn : n = 0
  · simp [hn]
  · simp only [beq_iff_eq, hn, ↓reduceIte]
    exact (nodup_range (n + 1)).filter _

/-! ## `listProd` and `radical` lemmas -/

theorem listProd_append (l₁ l₂ : List Nat) :
    listProd (l₁ ++ l₂) = listProd l₁ * listProd l₂ := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a l ih => simp [listProd, ih, Nat.mul_assoc]

theorem listProd_pos {l : List Nat} (h : ∀ x ∈ l, 0 < x) : 0 < listProd l := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    simp only [listProd]
    exact Nat.mul_pos (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem listProd_pow (l : List Nat) (k : Nat) :
    listProd l ^ k = listProd (l.map (· ^ k)) := by
  induction l with
  | nil => simp [listProd]
  | cons a l ih =>
    simp only [listProd, List.map_cons, Nat.mul_pow, ih]

theorem listProd_erase_mul {l : List Nat} {a : Nat} (ha : a ∈ l) :
    a * listProd (l.erase a) = listProd l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    by_cases hab : b = a
    · subst hab
      simp [List.erase_cons_head, listProd]
    · have hne : (b == a) = false := beq_false_of_ne hab
      simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, listProd]
      have ha' : a ∈ l := by
        rcases List.mem_cons.mp ha with rfl | h
        · exact absurd rfl hab
        · exact h
      rw [← ih ha']
      rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]

theorem listProd_le_of_subset {l₁ l₂ : List Nat} (hnodup : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) (hpos : ∀ x ∈ l₂, 0 < x) :
    listProd l₁ ≤ listProd l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    exact listProd_pos hpos
  | cons a l ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨ha_not, hl_nodup⟩
    have ha2 : a ∈ l₂ := hsub a (by simp)
    have hsub' : ∀ x ∈ l, x ∈ l₂.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      exact List.mem_erase_of_ne hxa |>.mpr (hsub x (by simp [hx]))
    have hpos' : ∀ x ∈ l₂.erase a, 0 < x := fun x hx => hpos x (List.mem_of_mem_erase hx)
    have hle := ih hl_nodup hsub' hpos'
    rw [listProd, ← listProd_erase_mul ha2]
    exact Nat.mul_le_mul_left a hle

theorem listProd_coprime_of_all {l : List Nat} {a : Nat} (h : ∀ x ∈ l, Nat.Coprime a x) :
    Nat.Coprime a (listProd l) := by
  induction l with
  | nil => simp [listProd]
  | cons x l ih =>
    simp only [listProd]
    exact (h x (by simp)).mul_right (ih fun y hy => h y (by simp [hy]))

theorem listProd_dvd_of_primes {l : List Nat} {m k : Nat} (hnodup : l.Nodup)
    (hprime : ∀ p ∈ l, IsPrime p) (hdvd : ∀ p ∈ l, p ^ k ∣ m) :
    listProd l ^ k ∣ m := by
  induction l with
  | nil => simp [listProd]
  | cons p l ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hp_not, hl_nodup⟩
    have hp : IsPrime p := hprime p (by simp)
    have h1 : p ^ k ∣ m := hdvd p (by simp)
    have h2 : listProd l ^ k ∣ m :=
      ih hl_nodup (fun q hq => hprime q (by simp [hq])) (fun q hq => hdvd q (by simp [hq]))
    have hcop_base : Nat.Coprime p (listProd l) := by
      apply listProd_coprime_of_all
      intro q hq
      have hne : p ≠ q := fun h => hp_not (h ▸ hq)
      exact isPrime_coprime_of_ne hp (hprime q (by simp [hq])) hne
    have hcop : Nat.Coprime (p ^ k) (listProd l ^ k) := (hcop_base.pow_left k).pow_right k
    rw [listProd, Nat.mul_pow]
    exact hcop.mul_dvd_of_dvd_of_dvd h1 h2

theorem radical_pos (n : Nat) : 0 < radical n := by
  apply listProd_pos
  intro p hp
  have := (mem_primeFactorsList.mp hp).2.1.1
  omega

theorem radical_sq_le_of_powerful {m : Nat} (hm_pos : 0 < m) (hm : Powerful m) :
    radical m ^ 2 ≤ m := by
  apply Nat.le_of_dvd hm_pos
  apply listProd_dvd_of_primes (primeFactorsList_nodup m)
  · intro p hp; exact (mem_primeFactorsList.mp hp).2.1
  · intro p hp
    rcases mem_primeFactorsList.mp hp with ⟨_, hp_prime, hp_dvd⟩
    have h := hm p hp_prime hp_dvd
    simpa [Nat.pow_two] using h

theorem radical_mul_le (x y : Nat) : radical (x * y) ≤ radical x * radical y := by
  by_cases hx : x = 0
  · subst hx
    have h1 : radical 0 = 1 := by simp [radical, primeFactorsList, listProd]
    rw [Nat.zero_mul, h1, Nat.one_mul]
    exact radical_pos y
  by_cases hy : y = 0
  · subst hy
    have h1 : radical 0 = 1 := by simp [radical, primeFactorsList, listProd]
    rw [Nat.mul_zero, h1, Nat.mul_one]
    exact radical_pos x
  unfold radical
  rw [← listProd_append]
  apply listProd_le_of_subset (primeFactorsList_nodup (x * y))
  · intro p hp
    rcases mem_primeFactorsList.mp hp with ⟨_, hp_prime, hp_dvd⟩
    rw [List.mem_append]
    rcases isPrime_dvd_mul hp_prime hp_dvd with hdx | hdy
    · exact Or.inl (mem_primeFactorsList.mpr ⟨hx, hp_prime, hdx⟩)
    · exact Or.inr (mem_primeFactorsList.mpr ⟨hy, hp_prime, hdy⟩)
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with h | h
    · have := (mem_primeFactorsList.mp h).2.1.1; omega
    · have := (mem_primeFactorsList.mp h).2.1.1; omega

theorem radical_two_pow_le (n : Nat) : radical (2 ^ n) ≤ 2 := by
  unfold radical
  have hsub : ∀ p ∈ primeFactorsList (2 ^ n), p ∈ [2] := by
    intro p hp
    rcases mem_primeFactorsList.mp hp with ⟨_, hp_prime, hp_dvd⟩
    have h2 : p ∣ 2 := isPrime_dvd_pow hp_prime hp_dvd
    rcases isPrime_two.2 p h2 with h1 | h2'
    · have := hp_prime.1; omega
    · simp [h2']
  have hle := listProd_le_of_subset (primeFactorsList_nodup (2 ^ n)) hsub (by simp)
  simpa [listProd] using hle

/-! ## Erdős's 1932 primorial bound `rad(n!) ≤ 4^n` -/

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih => simp only [fact]; exact Nat.mul_pos (by omega) ih

theorem dvd_fact_of_le {p n : Nat} (hp : 0 < p) (hle : p ≤ n) : p ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases h : p = n + 1
    · subst h; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem isPrime_dvd_fact_iff {p n : Nat} (hp : IsPrime p) : p ∣ fact n ↔ p ≤ n := by
  constructor
  · intro hd
    induction n with
    | zero =>
      simp only [fact] at hd
      have hle := Nat.le_of_dvd (by omega) hd
      have := hp.1; omega
    | succ n ih =>
      simp only [fact] at hd
      rcases isPrime_dvd_mul hp hd with h1 | h2
      · exact Nat.le_of_dvd (by omega) h1
      · have := ih h2; omega
  · intro hle
    exact dvd_fact_of_le (by have := hp.1; omega) hle

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ∀ m k, m < k → choose m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => simp [choose, ihm k (by omega), ihm (k + 1) (by omega)]
    simp [choose, ih, h0 n (n + 1) (by omega)]

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [choose, ih (k := k) (by omega), ih (k := k + 1) (by omega)]

theorem choose_mul_fact (n k : Nat) (h : k ≤ n) :
    choose n k * fact k * fact (n - k) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [choose, fact]
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [choose_self, fact]
      · have h1 := ih k (by omega)
        have h2 := ih (k + 1) (by omega)
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : n + 1 - (k + 1) = n - k := by omega
        rw [hsub2, choose]
        -- Goal: (choose n k + choose n (k + 1)) * fact (k + 1) * fact (n - k) = fact (n + 1)
        have lhs1 : choose n k * fact (k + 1) * fact (n - k) = (k + 1) * fact n := by
          calc
            choose n k * fact (k + 1) * fact (n - k)
                = choose n k * ((k + 1) * fact k) * fact (n - k) := by rfl
            _ = (k + 1) * (choose n k * fact k * fact (n - k)) := by ac_rfl
            _ = (k + 1) * fact n := by rw [h1]
        have lhs2 : choose n (k + 1) * fact (k + 1) * fact (n - k) = (n - k) * fact n := by
          calc
            choose n (k + 1) * fact (k + 1) * fact (n - k)
                = choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) := by
                    rw [hsub1, fact]; rfl
            _ = (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
            _ = (n - k) * fact n := by rw [h2]
        rw [Nat.add_mul, Nat.add_mul, lhs1, lhs2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  have hm := choose_mul_fact n k h
  have hf := fact_pos n
  apply Classical.byContradiction; intro hc
  have h0 : choose n k = 0 := by omega
  rw [h0] at hm
  simp at hm
  omega

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact n k h
  have h2 := choose_mul_fact n (n - k) (Nat.sub_le n k)
  have hsub : n - (n - k) = k := by omega
  rw [hsub] at h2
  have h3 : choose n (n - k) * (fact (n - k) * fact k) = choose n k * (fact (n - k) * fact k) := by
    calc
      choose n (n - k) * (fact (n - k) * fact k)
          = choose n (n - k) * fact (n - k) * fact k := (Nat.mul_assoc _ _ _).symm
      _ = fact n := h2
      _ = choose n k * fact k * fact (n - k) := h1.symm
      _ = choose n k * (fact (n - k) * fact k) := by rw [Nat.mul_assoc, Nat.mul_comm (fact k)]
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos _) (fact_pos _)) h3

def sumChoose : Nat → Nat → Nat
  | n, 0 => choose n 0
  | n, k + 1 => sumChoose n k + choose n (k + 1)

theorem sumChoose_all (n : Nat) : sumChoose n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    -- Prove auxiliary: sumChoose (n + 1) k = sumChoose n k + (if k = 0 then 0 else sumChoose n (k - 1))
    have haux : ∀ k, sumChoose (n + 1) (k + 1) = sumChoose n (k + 1) + sumChoose n k := by
      intro k
      induction k with
      | zero => simp [sumChoose, choose]; omega
      | succ k ihk =>
        rw [sumChoose, ihk, choose]
        have hs1 : sumChoose n (k + 1 + 1) = sumChoose n (k + 1) + choose n (k + 1 + 1) := rfl
        have hs2 : sumChoose n (k + 1) = sumChoose n k + choose n (k + 1) := rfl
        omega
    rw [haux n]
    have htop : sumChoose n (n + 1) = sumChoose n n := by
      simp [sumChoose, choose_eq_zero_of_lt (by omega : n < n + 1)]
    rw [htop, ih, Nat.pow_succ]
    omega

theorem choose_add_succ_le_sumChoose (n k : Nat) (h : k + 1 ≤ n) :
    choose n k + choose n (k + 1) ≤ sumChoose n n := by
  have hmono : ∀ m, k + 1 ≤ m → choose n k + choose n (k + 1) ≤ sumChoose n m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ihm =>
      by_cases heq : k + 1 = m + 1
      · have hkm : k = m := by omega
        subst hkm
        simp only [sumChoose]
        have hle : choose n k ≤ sumChoose n k := by
          cases k with
          | zero => exact Nat.le_refl _
          | succ k' => simp [sumChoose]
        omega
      · have := ihm (by omega)
        simp only [sumChoose]
        omega
  exact hmono n h

theorem choose_two_mul_add_one_le (m : Nat) : choose (2 * m + 1) m ≤ 4 ^ m := by
  have hle := choose_add_succ_le_sumChoose (2 * m + 1) m (by omega)
  rw [sumChoose_all] at hle
  have hsym : choose (2 * m + 1) (m + 1) = choose (2 * m + 1) m := by
    have h := choose_symm (n := 2 * m + 1) (k := m) (by omega)
    have hsub : 2 * m + 1 - m = m + 1 := by omega
    rw [hsub] at h; exact h
  rw [hsym] at hle
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [Nat.pow_succ, Nat.pow_mul]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4, Nat.mul_comm]
  omega

def primorial (n : Nat) : Nat :=
  listProd ((List.range (n + 1)).filter isPrimeB)

theorem primorial_le_four_pow (n : Nat) : primorial n ≤ 4 ^ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      let N := k + 3
      by_cases hEven : N % 2 = 0
      · have hnotp : isPrimeB N = false := by
          apply Classical.byContradiction; intro hc
          have htrue : isPrimeB N = true := by cases h : isPrimeB N <;> simp_all
          have hp := isPrimeB_eq_true.mp htrue
          have h2dvd : 2 ∣ N := Nat.dvd_iff_mod_eq_zero.mpr hEven
          rcases hp.2 2 h2dvd with h1 | h2 <;> omega
        have hlist : (List.range (N + 1)).filter isPrimeB = (List.range N).filter isPrimeB := by
          rw [List.range_succ, List.filter_append]
          simp [hnotp]
        have hIH := ih (N - 1) (by omega)
        have hN : N - 1 + 1 = N := by omega
        unfold primorial at hIH ⊢
        rw [hlist, ← hN]
        calc
          listProd ((List.range (N - 1 + 1)).filter isPrimeB) ≤ 4 ^ (N - 1) := hIH
          _ ≤ 4 ^ N := Nat.pow_le_pow_right (by omega) (by omega)
      · let m := N / 2
        have hNm : N = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        let lo := (List.range (m + 2)).filter isPrimeB
        let hi := ((List.range (2 * m + 2)).filter fun p => isPrimeB p && decide (m + 2 ≤ p))
        have hall_sub : ∀ p ∈ (List.range (2 * m + 2)).filter isPrimeB, p ∈ lo ++ hi := by
          intro p hp
          simp only [List.mem_filter, List.mem_range] at hp
          rw [List.mem_append]
          by_cases hle : p < m + 2
          · exact Or.inl (by simp [lo, hle, hp.2])
          · exact Or.inr (by simp [hi, hp.1, hp.2]; omega)
        have hpos_app : ∀ p ∈ lo ++ hi, 0 < p := by
          intro p hp
          rw [List.mem_append] at hp
          rcases hp with h | h
          · simp only [lo, List.mem_filter, isPrimeB_eq_true] at h
            have := h.2.1; omega
          · simp only [hi, List.mem_filter, Bool.and_eq_true, isPrimeB_eq_true] at h
            have := h.2.1.1; omega
        have hsplit : primorial (2 * m + 1) ≤ primorial (m + 1) * listProd hi := by
          unfold primorial
          rw [← listProd_append]
          exact listProd_le_of_subset ((nodup_range (2 * m + 2)).filter _) hall_sub hpos_app
        have hhi_le : listProd hi ≤ choose (2 * m + 1) m := by
          have h1 : listProd hi ^ 1 ∣ choose (2 * m + 1) m := by
            apply listProd_dvd_of_primes ((nodup_range (2 * m + 2)).filter _)
            · intro p hp
              simp only [List.mem_filter, Bool.and_eq_true, isPrimeB_eq_true] at hp
              exact hp.2.1
            · intro p hp
              simp only [List.mem_filter, List.mem_range, Bool.and_eq_true,
                isPrimeB_eq_true, decide_eq_true_eq] at hp
              rcases hp with ⟨hp_lt, hp_prime, hp_ge⟩
              have hfact : p ∣ fact (2 * m + 1) :=
                (isPrime_dvd_fact_iff hp_prime).mpr (by omega)
              have hcm := choose_mul_fact (2 * m + 1) m (by omega)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rw [hsub] at hcm
              rw [← hcm] at hfact
              have hnd1 : ¬ p ∣ fact (m + 1) := by
                rw [isPrime_dvd_fact_iff hp_prime]; omega
              have hnd2 : ¬ p ∣ fact m := by
                rw [isPrime_dvd_fact_iff hp_prime]; omega
              rcases isPrime_dvd_mul hp_prime hfact with h12 | h3
              · rcases isPrime_dvd_mul hp_prime h12 with h1 | h2
                · rw [Nat.pow_one]; exact h1
                · exact absurd h2 hnd2
              · exact absurd h3 hnd1
          rw [Nat.pow_one] at h1
          exact Nat.le_of_dvd (choose_pos (by omega)) h1
        have hIH := ih (m + 1) (by omega)
        change primorial N ≤ 4 ^ N
        rw [hNm]
        calc
          primorial (2 * m + 1) ≤ primorial (m + 1) * listProd hi := hsplit
          _ ≤ 4 ^ (m + 1) * choose (2 * m + 1) m := Nat.mul_le_mul hIH hhi_le
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul_left _ (choose_two_mul_add_one_le m)
          _ = 4 ^ (2 * m + 1) := by rw [← Nat.pow_add]; congr 1; omega

theorem radical_fact_le (n : Nat) : radical (fact n) ≤ 4 ^ n := by
  have hsub : ∀ p ∈ primeFactorsList (fact n), p ∈ (List.range (n + 1)).filter isPrimeB := by
    intro p hp
    rcases mem_primeFactorsList.mp hp with ⟨_, hp_prime, hp_dvd⟩
    have hle : p ≤ n := (isPrime_dvd_fact_iff hp_prime).mp hp_dvd
    simp only [List.mem_filter, List.mem_range, isPrimeB_eq_true]
    exact ⟨by omega, hp_prime⟩
  have hpos : ∀ p ∈ (List.range (n + 1)).filter isPrimeB, 0 < p := by
    intro p hp
    simp only [List.mem_filter, isPrimeB_eq_true] at hp
    have := hp.2.1; omega
  calc
    radical (fact n) ≤ primorial n :=
      listProd_le_of_subset (primeFactorsList_nodup (fact n)) hsub hpos
    _ ≤ 4 ^ n := primorial_le_four_pow n

/-! ## Elementary growth & coprimality helpers -/

theorem pow_le_fact_add (M k : Nat) : M ^ k ≤ fact (M + k) := by
  induction k with
  | zero => have := fact_pos M; simp; omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.add_succ, fact, Nat.mul_comm (M ^ k) M]
    exact Nat.mul_le_mul (by omega) ih

theorem pow_4096_lt_fact {n : Nat} (hn : 13 * 8192 + 1 ≤ n) : 4096 ^ n < fact n := by
  let M := 8192
  let k := n - M
  have hn_eq : M + k = n := by omega
  have h1 : M ^ k ≤ fact n := by rw [← hn_eq]; exact pow_le_fact_add M k
  have h2 : M ^ k = 2 ^ k * 4096 ^ k := by
    have hM2 : M = 2 * 4096 := rfl
    rw [hM2, Nat.mul_pow]
  have h3 : 4096 ^ M < 2 ^ k := by
    have h4096 : (4096 : Nat) = 2 ^ 12 := rfl
    rw [h4096, ← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have h4 : 4096 ^ n = 4096 ^ M * 4096 ^ k := by rw [← Nat.pow_add, hn_eq]
  rw [h4]
  calc
    4096 ^ M * 4096 ^ k < 2 ^ k * 4096 ^ k :=
      Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega))
    _ = M ^ k := h2.symm
    _ ≤ fact n := h1

theorem coprime_self_succ (x : Nat) : Nat.Coprime x (x + 1) := by
  unfold Nat.Coprime
  have h : Nat.gcd x (x + 1) ∣ 1 := by
    have h1 := Nat.gcd_dvd_left x (x + 1)
    have h2 := Nat.gcd_dvd_right x (x + 1)
    have hsub := Nat.dvd_sub h2 h1
    rw [Nat.add_sub_cancel_left] at hsub
    exact hsub
  exact Nat.eq_one_of_dvd_one h

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; omega

theorem le_fact (n : Nat) : n ≤ fact n := by
  induction n with
  | zero => simp [fact]
  | succ n ih =>
    simp only [fact]
    have := fact_pos n
    have : n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
    calc n + 1 = (n + 1) * 1 := this
      _ ≤ (n + 1) * fact n := Nat.mul_le_mul_left _ (by omega)

/-! ## Main Theorems: All four parts of Erdős Problem #936 + Brocard finiteness -/

/-- Erdős #936, Part 1: `2^n + 1` is powerful for only finitely many `n`. -/
theorem erdos_936_two_pow_add_one (hABC : ClassicalABC_Half) :
    EventuallyNotPowerful (fun n => 2 ^ n + 1) := by
  rcases hABC with ⟨B, hB⟩
  refine ⟨max 6 (B + 1), fun n hn hpow => ?_⟩
  have hn6 : 6 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnB : B + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let c := 2 ^ n + 1
  have hrad_le : radical (1 * 2 ^ n * c) ≤ 2 * radical c := by
    rw [Nat.one_mul]
    calc
      radical (2 ^ n * c) ≤ radical (2 ^ n) * radical c := radical_mul_le _ _
      _ ≤ 2 * radical c := Nat.mul_le_mul_right _ (radical_two_pow_le n)
  have hrad_sq : radical (1 * 2 ^ n * c) ^ 2 ≤ 4 * c := by
    calc
      radical (1 * 2 ^ n * c) ^ 2 ≤ (2 * radical c) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = 4 * radical c ^ 2 := by rw [Nat.mul_pow]
      _ ≤ 4 * c := Nat.mul_le_mul_left 4 (radical_sq_le_of_powerful (Nat.zero_lt_succ _) hpow)
  have h64 : 64 < c := by
    have : 64 ≤ 2 ^ n := Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) hn6)
    omega
  have hrad6 : radical (1 * 2 ^ n * c) ^ 6 < c ^ 4 := by
    calc
      radical (1 * 2 ^ n * c) ^ 6 = (radical (1 * 2 ^ n * c) ^ 2) ^ 3 := by
        rw [← Nat.pow_mul]
      _ ≤ (4 * c) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
      _ = 64 * c ^ 3 := by rw [Nat.mul_pow]
      _ < c * c ^ 3 := Nat.mul_lt_mul_of_pos_right h64 (Nat.pow_pos (by omega))
      _ = c ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hc_le : c ≤ B :=
    hB 1 (2 ^ n) c (by omega) (Nat.pow_pos (by omega)) (by omega)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _) (coprime_self_succ _)
      (by omega) hrad6
  have hlt := lt_two_pow n
  omega

/-- Erdős #936, Part 2: `2^n - 1` is powerful for only finitely many `n`. -/
theorem erdos_936_two_pow_sub_one (hABC : ClassicalABC_Half) :
    EventuallyNotPowerful (fun n => 2 ^ n - 1) := by
  rcases hABC with ⟨B, hB⟩
  refine ⟨max 7 (B + 1), fun n hn hpow => ?_⟩
  have hn7 : 7 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnB : B + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let c := 2 ^ n
  have hc_ge : 128 ≤ c :=
    Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) hn7)
  have hb_pos : 0 < c - 1 := by omega
  have hrad_le : radical (1 * (c - 1) * c) ≤ 2 * radical (c - 1) := by
    rw [Nat.one_mul, Nat.mul_comm (c - 1) c]
    calc
      radical (c * (c - 1)) ≤ radical c * radical (c - 1) := radical_mul_le _ _
      _ ≤ 2 * radical (c - 1) := Nat.mul_le_mul_right _ (radical_two_pow_le n)
  have hrad_sq : radical (1 * (c - 1) * c) ^ 2 ≤ 4 * c := by
    calc
      radical (1 * (c - 1) * c) ^ 2 ≤ (2 * radical (c - 1)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = 4 * radical (c - 1) ^ 2 := by rw [Nat.mul_pow]
      _ ≤ 4 * (c - 1) := Nat.mul_le_mul_left 4 (radical_sq_le_of_powerful hb_pos hpow)
      _ ≤ 4 * c := Nat.mul_le_mul_left 4 (Nat.sub_le _ _)
  have hrad6 : radical (1 * (c - 1) * c) ^ 6 < c ^ 4 := by
    calc
      radical (1 * (c - 1) * c) ^ 6 = (radical (1 * (c - 1) * c) ^ 2) ^ 3 := by
        rw [← Nat.pow_mul]
      _ ≤ (4 * c) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
      _ = 64 * c ^ 3 := by rw [Nat.mul_pow]
      _ < c * c ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = c ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hcop : Nat.Coprime (c - 1) c := by
    have h := coprime_self_succ (c - 1)
    have heq : c - 1 + 1 = c := by omega
    rw [heq] at h; exact h
  have hc_le : c ≤ B :=
    hB 1 (c - 1) c (by omega) hb_pos (by omega)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _) hcop
      (by omega) hrad6
  have hlt := lt_two_pow n
  omega

/-- Erdős #936, Part 3: `n! + 1` is powerful for only finitely many `n`. -/
theorem erdos_936_factorial_add_one (hABC : ClassicalABC_Half) :
    EventuallyNotPowerful (fun n => fact n + 1) := by
  rcases hABC with ⟨B, hB⟩
  refine ⟨max (13 * 8192 + 1) (B + 1), fun n hn hpow => ?_⟩
  have hn0 : 13 * 8192 + 1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnB : B + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let c := fact n + 1
  have hrad_le : radical (1 * fact n * c) ≤ 4 ^ n * radical c := by
    rw [Nat.one_mul]
    calc
      radical (fact n * c) ≤ radical (fact n) * radical c := radical_mul_le _ _
      _ ≤ 4 ^ n * radical c := Nat.mul_le_mul_right _ (radical_fact_le n)
  have hrad_sq : radical (1 * fact n * c) ^ 2 ≤ 16 ^ n * c := by
    calc
      radical (1 * fact n * c) ^ 2 ≤ (4 ^ n * radical c) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = 16 ^ n * radical c ^ 2 := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
      _ ≤ 16 ^ n * c := Nat.mul_le_mul_left _ (radical_sq_le_of_powerful (by omega) hpow)
  have h4096 : 4096 ^ n < c := Nat.lt_trans (pow_4096_lt_fact hn0) (Nat.lt_succ_self _)
  have hrad6 : radical (1 * fact n * c) ^ 6 < c ^ 4 := by
    calc
      radical (1 * fact n * c) ^ 6 = (radical (1 * fact n * c) ^ 2) ^ 3 := by
        rw [← Nat.pow_mul]
      _ ≤ (16 ^ n * c) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
      _ = 4096 ^ n * c ^ 3 := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul]
      _ < c * c ^ 3 := Nat.mul_lt_mul_of_pos_right h4096 (Nat.pow_pos (by omega))
      _ = c ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hc_le : c ≤ B :=
    hB 1 (fact n) c (by omega) (fact_pos n) (by omega)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _) (coprime_self_succ _)
      (by omega) hrad6
  have hle := le_fact n
  omega

/-- Erdős #936, Part 4: `n! - 1` is powerful for only finitely many `n`. -/
theorem erdos_936_factorial_sub_one (hABC : ClassicalABC_Half) :
    EventuallyNotPowerful (fun n => fact n - 1) := by
  rcases hABC with ⟨B, hB⟩
  refine ⟨max (13 * 8192 + 1) (B + 1), fun n hn hpow => ?_⟩
  have hn0 : 13 * 8192 + 1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnB : B + 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let c := fact n
  have h4096 : 4096 ^ n < c := pow_4096_lt_fact hn0
  have hc_ge : 2 ≤ c := by
    have h1 : 2 ≤ 4096 ^ n :=
      Nat.le_trans (by decide : 2 ≤ 4096 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hb_pos : 0 < c - 1 := by omega
  have hrad_le : radical (1 * (c - 1) * c) ≤ 4 ^ n * radical (c - 1) := by
    rw [Nat.one_mul, Nat.mul_comm (c - 1) c]
    calc
      radical (c * (c - 1)) ≤ radical c * radical (c - 1) := radical_mul_le _ _
      _ ≤ 4 ^ n * radical (c - 1) := Nat.mul_le_mul_right _ (radical_fact_le n)
  have hrad_sq : radical (1 * (c - 1) * c) ^ 2 ≤ 16 ^ n * c := by
    calc
      radical (1 * (c - 1) * c) ^ 2 ≤ (4 ^ n * radical (c - 1)) ^ 2 :=
        Nat.pow_le_pow_left hrad_le 2
      _ = 16 ^ n * radical (c - 1) ^ 2 := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
      _ ≤ 16 ^ n * (c - 1) :=
            Nat.mul_le_mul_left _ (radical_sq_le_of_powerful hb_pos hpow)
      _ ≤ 16 ^ n * c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hrad6 : radical (1 * (c - 1) * c) ^ 6 < c ^ 4 := by
    calc
      radical (1 * (c - 1) * c) ^ 6 = (radical (1 * (c - 1) * c) ^ 2) ^ 3 := by
        rw [← Nat.pow_mul]
      _ ≤ (16 ^ n * c) ^ 3 := Nat.pow_le_pow_left hrad_sq 3
      _ = 4096 ^ n * c ^ 3 := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 3, Nat.pow_mul]
      _ < c * c ^ 3 := Nat.mul_lt_mul_of_pos_right h4096 (Nat.pow_pos (by omega))
      _ = c ^ 4 := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hcop : Nat.Coprime (c - 1) c := by
    have h := coprime_self_succ (c - 1)
    have heq : c - 1 + 1 = c := by omega
    rw [heq] at h; exact h
  have hc_le : c ≤ B :=
    hB 1 (c - 1) c (by omega) hb_pos (fact_pos n)
      (Nat.coprime_one_left _) (Nat.coprime_one_left _) hcop
      (by omega) hrad6
  have hle := le_fact n
  omega

/-- Bonus corollary (Brocard's problem / Erdős #398 finiteness):
`n! + 1 = m^2` has only finitely many solutions (i.e., `n` is bounded). -/
theorem erdos_398_brocard_finite (hABC : ClassicalABC_Half) :
    ∃ N : Nat, ∀ n m : Nat, fact n + 1 = m * m → n < N := by
  rcases erdos_936_factorial_add_one hABC with ⟨N, hN⟩
  refine ⟨N, fun n m hm => ?_⟩
  apply Classical.byContradiction; intro hge
  have hle : N ≤ n := by omega
  apply hN n hle
  intro p hp hdvd
  dsimp only at hdvd ⊢
  rw [hm] at hdvd ⊢
  have hpm : p ∣ m := by
    rcases isPrime_dvd_mul hp hdvd with h | h <;> exact h
  rcases hpm with ⟨k, rfl⟩
  exact ⟨k * k, by
    rw [Nat.mul_assoc, Nat.mul_left_comm k p k, ← Nat.mul_assoc]⟩

/-! ## Definition sanity checks (guarding against vacuous definitions) -/

example : radical 12 = 6 := by decide
example : radical (2 ^ 5) = 2 := by decide
example : primorial 5 = 30 := by decide
example : fact 4 + 1 = 25 := by decide

example : Powerful (2 ^ 3 + 1) := by
  intro p hp hdvd
  have hle : p ≤ 9 := Nat.le_of_dvd (by decide) hdvd
  have hp2 := hp.1
  have h3 : p = 3 := by
    have hmod : 9 % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hcases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · rfl
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exfalso; rcases hp.2 3 (by decide) with h | h <;> omega
  subst h3
  decide

example : ¬ Powerful (2 ^ 4 + 1) := by
  intro h
  have h17 : IsPrime 17 := isPrimeB_eq_true.mp (by decide)
  have hsq : 17 * 17 ∣ 17 := h 17 h17 (Nat.dvd_refl 17)
  have hle : 17 * 17 ≤ 17 := Nat.le_of_dvd (by decide) hsq
  omega

#print axioms erdos_936_two_pow_add_one
#print axioms erdos_936_two_pow_sub_one
#print axioms erdos_936_factorial_add_one
#print axioms erdos_936_factorial_sub_one
#print axioms erdos_398_brocard_finite

end Erdos936Standalone
