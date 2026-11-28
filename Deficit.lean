import Streaming

/-! Exact streaming certificates for the focusing inequalities. -/
namespace A109671Research
open OeisA109671 Finset

def focusingDeficit : ℕ → ℕ
  | 0 => 0
  | n+1 => max (focusingDeficit n - a (n+1)) (2*a (n+1))

theorem focusingDeficit_le_iff (n t : ℕ) :
    focusingDeficit n ≤ t ↔
      ∀ j, 0<j → j≤n → 2*a j ≤ (∑ i ∈ Ico (j+1) (n+1), a i)+t := by
  induction n generalizing t with
  | zero => simp [focusingDeficit]; omega
  | succ n ih =>
    constructor
    · intro hd j hj hjn
      have hprev : focusingDeficit n ≤ t+a (n+1) := by
        rw [focusingDeficit] at hd
        omega
      have hlast : 2*a (n+1) ≤ t := by
        rw [focusingDeficit] at hd
        omega
      by_cases hjeq : j=n+1
      · subst j
        simpa using hlast
      · have h := (ih (t+a (n+1))).mp hprev j hj (by omega)
        rw [sum_Ico_succ_top (by omega)]
        omega
    · intro hall
      have hlast := hall (n+1) (by omega) le_rfl
      simp only [Ico_self,sum_empty,zero_add] at hlast
      have hprev : focusingDeficit n ≤ t+a (n+1) := by
        apply (ih _).mpr
        intro j hj hjn
        have h := hall j hj (by omega)
        rw [sum_Ico_succ_top (by omega)] at h
        omega
      rw [focusingDeficit]
      omega

theorem focus_iff_deficit (n : ℕ) : Focus (n+1) ↔ focusingDeficit n ≤ 2 := by
  rw [focusingDeficit_le_iff]
  unfold Focus
  constructor <;> intro h j hj hn <;> exact h j hj (by omega)

lemma deficit_linear_bound (n : ℕ) : focusingDeficit n ≤ n+1 := by
  induction n with
  | zero => simp [focusingDeficit]
  | succ n ih =>
    have h := linear_bound (n+1)
    rw [focusingDeficit]
    omega

lemma deficit_last (n : ℕ) (hn : 0<n) : 2*a n ≤ focusingDeficit n := by
  have h := (focusingDeficit_le_iff n (focusingDeficit n)).mp le_rfl n hn le_rfl
  simpa using h

lemma deficit_pos (n : ℕ) (hn : 0<n) : 2 ≤ focusingDeficit n := by
  have h := deficit_last n hn
  have hp := pos n hn
  omega

lemma sum_shift_block (C L : ℕ)
    (hblock : ∀ k, 0<k → k≤L → a (C+k)=3*a k)
    (l : ℕ) (hl : 0<l) :
    (∑ i ∈ Ico (C+l) (C+(L+1)), a i) = 3*∑ i ∈ Ico l (L+1), a i := by
  rw [Nat.add_comm C l, Nat.add_comm C (L+1), ← sum_Ico_add' a l (L+1) C, mul_sum]
  apply sum_congr rfl
  intro i hi
  have him := mem_Ico.mp hi
  simpa [Nat.add_comm] using hblock i (by omega) (by omega)

#print axioms focusingDeficit_le_iff

lemma sum_prefix_lower_bound (L : ℕ) : L ≤ ∑ i ∈ Ico 1 (L+1), a i := by
  calc
    L = ∑ i ∈ Ico 1 (L+1), 1 := by simp
    _ ≤ ∑ i ∈ Ico 1 (L+1), a i := by
      apply sum_le_sum
      intro i hi
      exact pos i (by have := mem_Ico.mp hi; omega)

theorem deficit_three_block (C L : ℕ) (hL : 0<L) (hC : C=3*(L+1))
    (hblock : ∀ k, 0<k → k≤L → a (C+k)=3*a k) :
    focusingDeficit (C+L) = 3*focusingDeficit L := by
  have hmin := deficit_pos L hL
  have hsum := sum_shift_block C L hblock 1 (by omega)
  have hsum0 := sum_prefix_lower_bound L
  apply Nat.le_antisymm
  · apply (focusingDeficit_le_iff _ _).mpr
    intro j hj hjn
    by_cases hjC : j≤C
    · have hb := linear_bound j
      have hm := sum_mono (l := C+1) (u := C+(L+1)) (L := j+1) (U := C+L+1)
        (by omega) (by omega)
      omega
    · let k := j-C
      have hk : 0<k := by dsimp [k]; omega
      have hkL : k≤L := by dsimp [k]; omega
      have hjk : j=C+k := by dsimp [k]; omega
      have hs := sum_shift_block C L hblock (k+1) (by omega)
      have hd := (focusingDeficit_le_iff L (focusingDeficit L)).mp le_rfl k hk hkL
      have htop : C+L+1=C+(L+1) := by omega
      rw [hjk, show C+k+1=C+(k+1) by omega, htop, hs, hblock k hk hkL]
      omega
  · have hlow : focusingDeficit L ≤ focusingDeficit (C+L)/3 := by
      apply (focusingDeficit_le_iff _ _).mpr
      intro k hk hkL
      have hd := (focusingDeficit_le_iff (C+L) (focusingDeficit (C+L))).mp le_rfl
        (C+k) (by omega) (by omega)
      have hs := sum_shift_block C L hblock (k+1) (by omega)
      rw [show C+k+1=C+(k+1) by omega, show C+L+1=C+(L+1) by omega,
        hs, hblock k hk hkL] at hd
      omega
    omega

theorem deficit_dyadic_step (j : ℕ) :
    focusingDeficit (2^(j+3)-1) = 3*focusingDeficit (2^(j+1)-1) := by
  let C := 2^j*6
  let L := 2^(j+1)-1
  have hp : 1≤2^j := Nat.one_le_pow j 2 (by omega)
  have hL : 0<L := by dsimp [L]; rw [pow_succ]; omega
  have hC : C=3*(L+1) := by dsimp [C,L]; rw [pow_succ]; omega
  have hblock : ∀ k, 0<k → k≤L → a (C+k)=3*a k := by
    intro k hk hkL
    exact seed_block seed_three j k hk (by dsimp [L] at hkL; omega)
  have h := deficit_three_block C L hL hC hblock
  have he : C+L=2^(j+3)-1 := by
    dsimp [C,L]
    rw [show j+3=j+1+1+1 by omega]
    simp only [pow_succ]
    omega
  rw [he] at h
  exact h

theorem deficit_dyadic_endpoint (m : ℕ) (hm : 0 < m) :
    focusingDeficit (2^m-1) = 2*a (2^m-1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m=1
    · subst m
      norm_num [focusingDeficit,one]
    by_cases hm2 : m=2
    · subst m
      norm_num [focusingDeficit,v_1,v_2,v_3]
    have hm3 : 3 ≤ m := by omega
    have he : m=(m-3)+3 := by omega
    rw [he,deficit_dyadic_step,dyadic_endpoint_step,ih _ (by omega) (by omega)]
    omega

#print axioms deficit_dyadic_endpoint

def scanDeficit (initial : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun d v ↦ max (d-v) (2*v)) initial

theorem scanDeficit_valuesFrom (n len : ℕ) (hn : 0<n) :
    scanDeficit (focusingDeficit (n-1)) (valuesFrom n len) =
      focusingDeficit (n+len-1) := by
  induction len generalizing n with
  | zero => simp [scanDeficit,valuesFrom]
  | succ len ih =>
    have he : (n-1)+1=n := by omega
    have hd : max (focusingDeficit (n-1)-a n) (2*a n)=focusingDeficit n := by
      conv_rhs => rw [← he,focusingDeficit]
      rw [he]
    simp only [scanDeficit,valuesFrom,List.foldl_cons,hd]
    have h := ih (n+1) (by omega)
    simpa [scanDeficit,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem scanDeficit_dyadic (m w : ℕ) (hm : 0 < m) (hw : w<2^m) :
    scanDeficit (2*dyadicEndpoint m) (dyadicListRow m w) = focusingDeficit (2^m+w) := by
  rw [dyadicListRow_correct m w hw,dyadicEndpoint_correct m hm,
    ← deficit_dyadic_endpoint m hm,scanDeficit_valuesFrom _ _ (by positivity)]
  congr 1

theorem seed_five : Seed 5 2268 := by
  have hD : focusingDeficit 2267=2 := by
    have h := scanDeficit_dyadic 11 219 (by omega) (by norm_num)
    have hc : scanDeficit (2*dyadicEndpoint 11) (dyadicListRow 11 219)=2 := by decide +kernel
    norm_num at h
    exact h.symm.trans hc
  have h0 : a 2268=4 := by
    have h := dyadicListRow_value 11 220 (by norm_num)
    have hc : (dyadicListRow 11 220).getD 220 0=4 := by decide +kernel
    norm_num at h
    exact h.symm.trans hc
  have h2 : a 2270=5 := by
    have h := dyadicListRow_value 11 222 (by norm_num)
    have hc : (dyadicListRow 11 222).getD 222 0=5 := by decide +kernel
    norm_num at h
    exact h.symm.trans hc
  refine ⟨by decide,by decide,?_,by omega,h2⟩
  exact (focus_iff_deficit 2267).mpr (by omega)

#print axioms seed_five
end A109671Research
