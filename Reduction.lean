import FormalConjectures.OEIS.«109671»
/-!
A conditional reduction of the surjectivity question, not a proof of surjectivity.
The focusing argument and block self-similarity follow Daniel Larsen,
Focusing Sequences and Self-Similarity, Fibonacci Quarterly 58 (2020), 231–240,
Definitions 3.1 and 3.7, Theorem 3.5 and Lemma 3.13.
https://www.fq.math.ca/Papers/58-3/larsen021620.pdf
The remaining conditions separate odd-prime focusing seeds from appearances of powers of two.
The 3-seed is checked inside this file using kernel-checked recurrence calculations.
-/

namespace OMA.R_OeisA109671_conjecture_R1
open OeisA109671

/-- Every prime at least five has a finite focusing seed. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ B : ℕ, (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B

/-- Every power of two from four onwards occurs at a positive index. -/
def H2 : Prop := ∀ e : ℕ, 2 ≤ e → ∃ n : ℕ, 0 < n ∧ a n = 2^e

lemma zero : a 0 = 0 := by rw [a]; norm_num
lemma one : a 1 = 1 := by rw [a]; norm_num

lemma even (n : ℕ) : a (2 * n) = a n := by
  by_cases hn : n = 0
  · subst n; rfl
  · rw [a]
    have h0 : 2 * n ≠ 0 := by omega
    have h1 : 2 * n ≠ 1 := by omega
    simp only [h0, h1, if_false, Nat.mul_mod_right, if_true]
    congr 1
    omega

lemma odd (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) =
      if a (2 * n - 1) > a n then a (2 * n - 1) - a n else a (2 * n - 1) + a n := by
  rw [a]
  have h0 : 2 * n + 1 ≠ 0 := by omega
  have h1 : 2 * n + 1 ≠ 1 := by omega
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1 - 1) / 2 = n := by omega
  have hsub : 2 * n + 1 - 2 = 2 * n - 1 := by omega
  simp only [h0, h1, hm, if_false, hdiv, hsub]

lemma pos (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; rw [one]; omega
    by_cases he : n % 2 = 0
    · have hn2 : n = 2 * (n / 2) := by omega
      rw [hn2, even]
      exact ih (n / 2) (by omega) (by omega)
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      rw [hn2, odd _ (by omega)]
      have hp := ih (2 * (n / 2) - 1) (by omega) (by omega)
      split_ifs with ht
      · omega
      · omega

lemma difference (n : ℕ) (hn : 0 < n) :
    a (2 * n + 1) + a n = a (2 * n - 1) ∨
      a (2 * n + 1) = a (2 * n - 1) + a n := by
  rw [odd n hn]
  split_ifs with h <;> omega

lemma parity (n : ℕ) (hn : 0 < n) : a n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; rw [one]; norm_num
    by_cases he : n % 2 = 0
    · have hn2 : n = 2 * (n / 2) := by omega
      have hp := ih (n / 2) (by omega) (by omega)
      rw [hn2, even]
      split_ifs at hp ⊢ <;> omega
    · have hn2 : n = 2 * (n / 2) + 1 := by omega
      have hp := ih (2 * (n / 2) - 1) (by omega) (by omega)
      have hq := ih (n / 2) (by omega) (by omega)
      rw [hn2, odd _ (by omega)]
      have hmod : n / 2 % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases h3 : n / 2 % 3 <;> split_ifs at hp hq ⊢ <;> first | contradiction | omega

open Finset

lemma split_sum (l u : ℕ) (h : l < u) :
    (∑ i ∈ Ico l u, a i) = a l + ∑ i ∈ Ico (l + 1) u, a i := by
  have hs := sum_Ico_consecutive a (m := l) (n := l + 1) (k := u) (by omega) (by omega)
  simpa using hs.symm

lemma sum_mono {l u L U : ℕ} (hl : L ≤ l) (hu : u ≤ U) :
    (∑ i ∈ Ico l u, a i) ≤ ∑ i ∈ Ico L U, a i := by
  apply sum_le_sum_of_subset
  intro i hi
  simp only [mem_Ico] at hi ⊢
  omega

lemma even_sum_le (l u : ℕ) :
    (∑ i ∈ Ico l u, a i) ≤ ∑ i ∈ Ico (2*l) (2*u), a i := by
  have he : (∑ i ∈ (Ico l u).image (fun i ↦ 2*i), a i) = ∑ i ∈ Ico l u, a i := by
    rw [sum_image]
    · simp only [even]
    · intro i hi j hj hij
      dsimp at hij
      omega
  rw [← he]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  simp only [mem_Ico] at hj ⊢
  omega

lemma focus_endpoint (n : ℕ) (hn : 0 < n) (h3 : n % 3 = 0) (hf : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) n) :
    a (2*n-1) = 1 := by
  have hb : ∀ k : ℕ, 0 < k → k ≤ n → a (2*k-1) ≤ (∑ i ∈ Ico k n, a i) + 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk hkn
      by_cases hk1 : k = 1
      · subst k
        norm_num [one]
      have hp := ih (k-1) (by omega) (by omega) (by omega)
      have hq := hf (k-1) (by omega) (by omega)
      have hsucc : k - 1 + 1 = k := by omega
      rw [hsucc] at hq
      rw [split_sum (k-1) n (by omega), hsucc] at hp
      have hkexpr : 2*k-1 = 2*(k-1)+1 := by omega
      rw [hkexpr, odd (k-1) (by omega)]
      split_ifs <;> omega
  have hb' := hb n hn le_rfl
  simp only [Ico_self, sum_empty, zero_add] at hb'
  have hp := parity (2*n-1) (by omega)
  have hm : (2*n-1) % 3 ≠ 0 := by omega
  rw [if_neg hm] at hp
  omega

/-- A focusing prefix whose endpoint is a multiple of three remains focusing after doubling. -/
lemma focus_double (n : ℕ) (hn : 0 < n) (h3 : n % 3 = 0) (hf : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) n) : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) (2*n) := by
  have hend := focus_endpoint n hn h3 hf
  have aux : ∀ d j : ℕ, d = 2*n-j → 0 < j → j < 2*n →
      2 * a j ≤ (∑ i ∈ Ico (j+1) (2*n), a i) + 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j hd hj hjn
      by_cases hlast : j = 2*n-1
      · have he : j+1 = 2*n := by omega
        rw [hlast, hend]
        omega
      by_cases he : j % 2 = 0
      · have hj2 : j = 2*(j/2) := by omega
        have hq := hf (j/2) (by omega) (by omega)
        have hs := (even_sum_le (j/2+1) n).trans
          (sum_mono (L := j+1) (by omega) le_rfl)
        have ha : a j = a (j/2) := (congrArg a hj2).trans (even _)
        rw [ha]
        omega
      · let k := (j+1)/2
        have hk : 0 < k := by dsimp [k]; omega
        have hkn : k < n := by dsimp [k]; omega
        have hjk : j = 2*k-1 := by dsimp [k]; omega
        have hjadd : j+1 = 2*k := by omega
        have hnext := ih (2*n-(2*k+1)) (by omega) (2*k+1) rfl (by omega) (by omega)
        have hq := hf k hk hkn
        have hs := even_sum_le (k+1) n
        have htail : 2*(k+1) = 2*k+1+1 := by omega
        rw [htail] at hs
        have hsum := split_sum (2*k) (2*n) (by omega)
        have hsum2 := split_sum (2*k+1) (2*n) (by omega)
        rw [even] at hsum
        have hdiff := difference k hk
        rw [← hjk] at hdiff
        rw [hjadd]
        omega
  intro j hj hjn
  exact aux (2*n-j) j rfl hj hjn

lemma focus_last (n : ℕ) (hn : 1 < n) (hf : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) n) : a (n-1) = 1 := by
  have h := hf (n-1) (by omega) (by omega)
  have he : n-1+1 = n := by omega
  rw [he] at h
  simp only [Ico_self, sum_empty, zero_add] at h
  have hp := pos (n-1) (by omega)
  omega

lemma focus_next (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) (hf : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) n) :
    a (n+1) = a n + 1 := by
  have hn2 : n = 2*(n/2) := by omega
  have hm : a (n/2) = a n := ((congrArg a hn2).trans (even _)).symm
  have hprev : a (2*(n/2)-1) = 1 := by rw [← hn2]; exact focus_last n hn hf
  have ho := odd (n/2) (by omega)
  have heq : 2*(n/2)+1 = n+1 := by omega
  rw [heq, hprev, hm] at ho
  have hp := pos n (by omega)
  split_ifs at ho <;> omega

lemma even_pow (j n : ℕ) : a (2^j*n) = a n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : 2^(j+1)*n = 2*(2^j*n) := by ring
    rw [he, even, ih]

lemma focus_pow (B j : ℕ) (hB : 0 < B) (h3 : B % 3 = 0) (hf : (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B) :
    (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) (2^j*B) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have he : 2^(j+1)*B = 2*(2^j*B) := by ring
    rw [he]
    apply focus_double _ (by positivity) _ ih
    simp [Nat.mul_mod, h3]

lemma seed_pos {p B : ℕ} (hs : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B) : 0 < p := by
  obtain ⟨hB, _, _, hp, _⟩ := hs
  omega

lemma seed_shift_one {p B : ℕ} (hs : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B) (j : ℕ) : a (2^j*(B/2)+1) = p := by
  obtain ⟨hB, h6, hf, hp, hp2⟩ := hs
  have he : B = 2*(B/2) := by omega
  cases j with
  | zero =>
    simp only [pow_zero, one_mul]
    have heq : 2*(B/2+1) = B+2 := by omega
    rw [← heq, even] at hp2
    exact hp2
  | succ j =>
    have ht : 2^(j+1)*(B/2) = 2^j*B := by
      calc
        _ = 2^j*(2*(B/2)) := by ring
        _ = 2^j*B := by rw [← he]
    rw [ht, focus_next]
    · rw [even_pow]; exact hp
    · have hpow : 1 ≤ 2^j := Nat.one_le_pow j 2 (by omega)
      have hB2 : 2 ≤ B := by omega
      nlinarith [Nat.mul_le_mul_right B hpow]
    · simp [Nat.mul_mod, show B % 2 = 0 by omega]
    · exact focus_pow B j hB (by omega) hf

lemma step_scale (p x y : ℕ) (hp : 0 < p) :
    (if p*x > p*y then p*x-p*y else p*x+p*y) =
      p * (if x > y then x-y else x+y) := by
  simp only [mul_lt_mul_iff_right₀ hp]
  split_ifs <;> simp [Nat.mul_sub_left_distrib, mul_add]

/-- The infinite self-similarity obtained from a finite focusing seed (Larsen, Lemma 3.13). -/
theorem seed_block {p B : ℕ} (hs : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B) (j : ℕ) :
    ∀ k : ℕ, 0 < k → k < 2^(j+1) → a (2^j*(B/2)+k) = p*a k := by
  have hp := seed_pos hs
  induction j with
  | zero =>
    intro k hk htop
    have hk1 : k = 1 := by norm_num at htop; omega
    subst k
    rw [seed_shift_one hs, one, mul_one]
  | succ j ih =>
    have hshift : 2^(j+1)*(B/2) = 2*(2^j*(B/2)) := by ring
    intro k
    induction k using Nat.strong_induction_on with
    | h k ik =>
      intro hk htop
      by_cases hk1 : k = 1
      · subst k
        rw [seed_shift_one hs, one, mul_one]
      have hhalf : k/2 < 2^(j+1) := by
        rw [show j+1+1 = (j+1)+1 by omega, pow_succ] at htop
        omega
      by_cases he : k % 2 = 0
      · have hk2 : k = 2*(k/2) := by omega
        have heq : 2^(j+1)*(B/2)+k = 2*(2^j*(B/2)+k/2) := by
          rw [hshift]
          omega
        rw [heq, even, ih (k/2) (by omega) hhalf]
        exact congrArg (fun x ↦ p*x) ((congrArg a hk2).trans (even _)).symm
      · have hk2 : k = 2*(k/2)+1 := by omega
        have hkhalf : 0 < k/2 := by omega
        have heq : 2^(j+1)*(B/2)+k = 2*(2^j*(B/2)+k/2)+1 := by
          rw [hshift]
          omega
        have hpre : 2*(2^j*(B/2)+k/2)-1 = 2^(j+1)*(B/2)+(k-2) := by
          rw [hshift]
          omega
        have hsmall := ik (k-2) (by omega) (by omega) (by omega)
        have hmid := ih (k/2) hkhalf hhalf
        have hkm : k-2 = 2*(k/2)-1 := by omega
        have ho := odd (k/2) hkhalf
        rw [← hk2] at ho
        rw [heq, odd _ (by omega), hpre, hsmall, hmid, hkm, ho, step_scale p _ _ hp]

lemma v_1 : a 1 = 1 := one
lemma v_2 : a 2 = 1 := (even 1).trans v_1
lemma v_3 : a 3 = 2 := by simpa [v_1] using odd 1 (by decide)
lemma v_4 : a 4 = 1 := (even 2).trans v_2
lemma v_5 : a 5 = 1 := by simpa [v_3, v_2] using odd 2 (by decide)
lemma v_6 : a 6 = 2 := (even 3).trans v_3
lemma v_7 : a 7 = 3 := by simpa [v_5, v_3] using odd 3 (by decide)
lemma v_8 : a 8 = 1 := (even 4).trans v_4
lemma v_9 : a 9 = 2 := by simpa [v_7, v_4] using odd 4 (by decide)
lemma v_10 : a 10 = 1 := (even 5).trans v_5
lemma v_11 : a 11 = 1 := by simpa [v_9, v_5] using odd 5 (by decide)
lemma v_12 : a 12 = 2 := (even 6).trans v_6
lemma v_14 : a 14 = 3 := (even 7).trans v_7

lemma seed_three : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) 3 12 := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro j hj htop
    interval_cases j <;> norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, v_1, v_2, v_3, v_4, v_5, v_6, v_7, v_8, v_9, v_10, v_11, v_12, v_14]
  · norm_num [v_12]
  · exact v_14

lemma seed_mul {p B : ℕ} (hs : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, 0 < k ∧ a k = p*a n := by
  refine ⟨2^n*(B/2)+n, by omega, seed_block hs n n hn ?_⟩
  have h := Nat.lt_two_pow_self (n := n+1)
  omega

lemma seed_similarity {p B : ℕ} (hs : (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B) (N : ℕ) :
    ∃ k : ℕ, ∀ m : ℕ, 0 < m → m < N → a (k+m) = p*a m := by
  refine ⟨2^N*(B/2), fun m hm hN ↦ seed_block hs N m hm ?_⟩
  have h := Nat.lt_two_pow_self (n := N+1)
  omega

/-- All odd-prime focusing seeds and appearances of powers of two suffice for surjectivity. -/
theorem surjective_of_seeds_and_powers
    (hseed : ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ B : ℕ, (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B)
    (hpow : ∀ e : ℕ, 2 ≤ e → ∃ n : ℕ, 0 < n ∧ a n = 2^e) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ a n = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    obtain ⟨e, t, ht, heq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
    by_cases ht1 : t = 1
    · have hmPow : m = 2^e := by simpa [ht1] using heq
      rw [hmPow]
      by_cases he0 : e = 0
      · subst e
        exact ⟨1, by decide, by simpa using one⟩
      by_cases he1 : e = 1
      · subst e
        exact ⟨3, by decide, by simpa using v_3⟩
      exact hpow e (by omega)
    · obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd ht1
      have hp2 : p ≠ 2 := by
        intro he
        subst p
        exact ht.not_two_dvd_nat hpt
      have hpm : p ∣ m := by
        rw [heq]
        exact dvd_mul_of_dvd_right hpt _
      have hdivpos : 0 < m/p := Nat.div_pos (Nat.le_of_dvd hm hpm) hp.pos
      obtain ⟨n, hn, han⟩ := ih (m/p) (Nat.div_lt_self hm hp.one_lt) hdivpos
      have hB : ∃ B : ℕ, (fun p B : ℕ ↦ 0 < B ∧ B % 6 = 0 ∧ (fun n : ℕ ↦ ∀ j : ℕ, 0 < j → j < n → 2 * a j ≤ (∑ i ∈ Finset.Ico (j + 1) n, a i) + 2) B ∧ a B + 1 = p ∧ a (B + 2) = p) p B := by
        by_cases hp3 : p = 3
        · subst p
          exact ⟨12, seed_three⟩
        · apply hseed p hp
          have hodd := hp.eq_two_or_odd.resolve_left hp2
          have hmin := hp.two_le
          omega
      obtain ⟨B, hs⟩ := hB
      obtain ⟨k, hk, hak⟩ := seed_mul hs hn
      exact ⟨k, hk, by rw [hak, han, Nat.mul_div_cancel' hpm]⟩


theorem main : H1 → H2 → type_of% @OeisA109671.conjecture := by
  exact surjective_of_seeds_and_powers

end OMA.R_OeisA109671_conjecture_R1
