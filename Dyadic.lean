import Framework

/-! Dyadic boundary formulas from Larsen (2020), Proposition 4.4,
derived from the kernel-checked 3-seed. -/
namespace A109671Research
open OeisA109671

lemma dyadic_endpoint_step (j : ℕ) :
    a (2^(j+3)-1) = 3*a (2^(j+1)-1) := by
  have hp : 1 ≤ 2^j := Nat.one_le_pow j 2 (by omega)
  have h := seed_block seed_three j (2^(j+1)-1)
    (by rw [pow_succ]; omega) (by omega)
  have he : 2^j*(12/2)+(2^(j+1)-1) = 2^(j+3)-1 := by
    norm_num
    simp only [show j+3 = j+1+1+1 by omega, pow_succ]
    omega
  rw [he] at h
  exact h

theorem dyadic_endpoint_odd (r : ℕ) : a (2^(2*r+1)-1) = 3^r := by
  induction r with
  | zero => norm_num [one]
  | succ r ih =>
    have he : 2*(r+1)+1 = 2*r+3 := by omega
    rw [he, dyadic_endpoint_step, ih, pow_succ]
    omega

theorem dyadic_endpoint_even (r : ℕ) : a (2^(2*r+2)-1) = 2*3^r := by
  induction r with
  | zero => norm_num [v_3]
  | succ r ih =>
    have he : 2*(r+1)+2 = (2*r+1)+3 := by omega
    rw [he, dyadic_endpoint_step]
    have hi : 2*r+1+1 = 2*r+2 := by omega
    rw [hi, ih, pow_succ]
    omega

#print axioms dyadic_endpoint_odd
#print axioms dyadic_endpoint_even

def greedyStep (x y : ℕ) : ℕ := if x > y then x-y else x+y

/-- Build the prefix at an even shift from the prefix at half that shift. -/
def boundaryAux (base previous : ℕ) (lower : Array ℕ) : ℕ → Array ℕ
  | 0 => #[base]
  | w+1 =>
    let out := boundaryAux base previous lower w
    let q := lower.getD ((w+1)/2) 0
    let v := if (w+1)%2 = 0 then q else
      greedyStep (if w = 0 then previous else out.getD (w-1) 0) q
    out.push v

@[simp] lemma boundaryAux_size (base previous : ℕ) (lower : Array ℕ) (w : ℕ) :
    (boundaryAux base previous lower w).size = w+1 := by
  induction w with
  | zero => simp [boundaryAux]
  | succ w ih => simp [boundaryAux, ih]

lemma getD_push (xs : Array ℕ) (x k : ℕ) :
    (xs.push x).getD k 0 = if k = xs.size then x else xs.getD k 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split_ifs <;> rfl

theorem boundaryAux_correct (C : ℕ) (hC : 0 < C) (he : C%2=0)
    (lower : Array ℕ) (w : ℕ)
    (hlower : ∀ k, k ≤ w/2 → lower.getD k 0 = a (C/2+k)) :
    ∀ k, k ≤ w → (boundaryAux (a C) (a (C-1)) lower w).getD k 0 = a (C+k) := by
  induction w with
  | zero =>
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [boundaryAux]
  | succ w ih =>
    have ih' := ih (fun k hk ↦ hlower k (by omega))
    intro k hk
    by_cases hk1 : k = w+1
    · subst k
      rw [boundaryAux, getD_push, boundaryAux_size, if_pos rfl]
      rw [hlower _ (by omega)]
      by_cases hp : (w+1)%2=0
      · rw [if_pos hp]
        have hn : C+(w+1) = 2*(C/2+(w+1)/2) := by omega
        rw [hn, even]
      · rw [if_neg hp]
        have hn : C+(w+1) = 2*(C/2+(w+1)/2)+1 := by omega
        rw [hn, odd _ (by omega)]
        have hprev : (if w = 0 then a (C-1)
            else (boundaryAux (a C) (a (C-1)) lower w).getD (w-1) 0) =
            a (2*(C/2+(w+1)/2)-1) := by
          by_cases hw : w=0
          · subst w
            norm_num
            congr 1
            omega
          · rw [if_neg hw, ih' _ (by omega)]
            congr 1
            omega
        rw [hprev]
        rfl
    · rw [boundaryAux, getD_push, boundaryAux_size, if_neg hk1]
      exact ih' k (by omega)

#print axioms boundaryAux_correct

def dyadicEndpoint (m : ℕ) : ℕ :=
  if m%2=0 then 2*3^((m-2)/2) else 3^((m-1)/2)

lemma dyadicEndpoint_correct (m : ℕ) (hm : 0 < m) :
    dyadicEndpoint m = a (2^m-1) := by
  unfold dyadicEndpoint
  split_ifs with he
  · have h := dyadic_endpoint_even ((m-2)/2)
    have hi : 2*((m-2)/2)+2 = m := by omega
    rw [hi] at h
    exact h.symm
  · have h := dyadic_endpoint_odd ((m-1)/2)
    have hi : 2*((m-1)/2)+1 = m := by omega
    rw [hi] at h
    exact h.symm

def dyadicRow : ℕ → ℕ → Array ℕ
  | 0, _ => #[1]
  | m+1, w => boundaryAux 1 (dyadicEndpoint (m+1)) (dyadicRow m (w/2)) w

/-- A prefix of width `w` needs only prefixes of widths `w/2, w/4, ...`,
regardless of the size of the shift `2^m`. -/
theorem dyadicRow_correct (m w : ℕ) (hw : w < 2^m) :
    ∀ k, k ≤ w → (dyadicRow m w).getD k 0 = a (2^m+k) := by
  induction m generalizing w with
  | zero =>
    have hw0 : w=0 := by norm_num at hw; omega
    subst w
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [dyadicRow, one]
  | succ m ih =>
    have hp : 0 < 2^(m+1) := pow_pos (by omega) _
    have he : 2^(m+1)%2=0 := by rw [pow_succ]; omega
    have hbase : a (2^(m+1)) = 1 := by
      simpa [one] using even_pow (m+1) 1
    have hhalf : 2^(m+1)/2=2^m := by rw [pow_succ]; omega
    have hwidth : w/2 < 2^m := by rw [pow_succ] at hw; omega
    have h := boundaryAux_correct (2^(m+1)) hp he (dyadicRow m (w/2)) w
      (fun k hk ↦ by rw [hhalf]; exact ih _ hwidth k hk)
    simpa only [dyadicRow, hbase, dyadicEndpoint_correct (m+1) (by omega)] using h

#print axioms dyadicRow_correct
end A109671Research
