import Boundary
import Deficit

/-! Focusing deficit at seed-copy boundaries. This justifies searching
and certifying new seeds using only a local boundary window. -/
namespace A109671Research
open OeisA109671

lemma deficit_scaled_copy (C p L : ℕ) (hL : 0<L)
    (hinit : focusingDeficit (C+1)=2*p)
    (hblock : ∀ k, 0<k → k≤L → a (C+k)=p*a k) :
    focusingDeficit (C+L)=p*focusingDeficit L := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases hL0 : L=0
    · subst L
      simpa [focusingDeficit,one,Nat.mul_comm] using hinit
    · have hi := ih (by omega) (fun k hk hkL ↦ hblock k hk (by omega))
      have hb := hblock (L+1) (by omega) le_rfl
      rw [← Nat.add_assoc] at hb
      rw [show C+(L+1)=(C+L)+1 by omega,focusingDeficit,hi,hb,
        focusingDeficit]
      rw [← Nat.mul_sub_left_distrib]
      have he : 2*(p*a (L+1))=p*(2*a (L+1)) := by ring
      rw [he,Nat.mul_max_mul_left]

theorem seed_right_deficit {p B d : ℕ} (hs : Seed p B)
    (hprefix : ∀ k, 0<k → k<2^d → a (B/2+k)=p*a k)
    (j : ℕ) (hj : 1≤j) :
    focusingDeficit (2^j*(B/2+2^d)-1)=2*p*dyadicEndpoint (j+d) := by
  let C := 2^j*(B/2)
  let L := 2^(j+d)-1
  obtain ⟨hB,h6,hF,hpB,hp2⟩ := hs
  have hs : Seed p B := ⟨hB,h6,hF,hpB,hp2⟩
  have hp := seed_pos hs
  have hBmin : 6≤B := by omega
  have hBhalf : 2*(B/2)=B := by omega
  have hpow : 1≤2^(j-1) := Nat.one_le_pow _ 2 (by omega)
  have hCexpr : C=2^(j-1)*B := by
    dsimp [C]
    have he : j=(j-1)+1 := by omega
    conv_lhs => rw [he,pow_succ]
    rw [mul_assoc,hBhalf]
  have hC : 2<C := by rw [hCexpr]; nlinarith
  have hFC : Focus C := by
    rw [hCexpr]
    exact focus_pow B (j-1) hB (by omega) hF
  have hDprev : focusingDeficit (C-1)=2 := by
    have hFocus : Focus ((C-1)+1) := by simpa [show C-1+1=C by omega] using hFC
    have hle := (focus_iff_deficit (C-1)).mp hFocus
    have hge := deficit_pos (C-1) (by omega)
    omega
  have haC : a C+1=p := by
    rw [hCexpr,even_pow]
    exact hpB
  have hDC : focusingDeficit C ≤ 2*p := by
    have he : C=(C-1)+1 := by omega
    conv_lhs => rw [he,focusingDeficit]
    rw [← he,hDprev]
    omega
  have hinit : focusingDeficit (C+1)=2*p := by
    have ha : a (C+1)=p := seed_shift_one hs j
    rw [focusingDeficit,ha]
    omega
  have hL : 0<L := by
    dsimp [L]
    have he : 1<2^(j+d) := one_lt_pow₀ (by omega) (by omega)
    omega
  have hblock : ∀ k, 0<k → k≤L → a (C+k)=p*a k := by
    intro k hk hkL
    apply seed_block_of_prefix hs hprefix j k hk
    rw [← pow_add]
    dsimp [L] at hkL
    omega
  have hcopy := deficit_scaled_copy C p L hL hinit hblock
  have hLend : focusingDeficit L=2*dyadicEndpoint (j+d) := by
    dsimp [L]
    rw [deficit_dyadic_endpoint _ (by omega),dyadicEndpoint_correct _ (by omega)]
  have htotal : 2^j*(B/2+2^d)-1=C+L := by
    dsimp [C,L]
    rw [mul_add,pow_add]
    have hn : 0<2^j*2^d := by positivity
    omega
  rw [htotal,hcopy,hLend]
  ring

theorem scanDeficit_seed_boundary {p B d : ℕ} (hs : Seed p B)
    (hprefix : ∀ k, 0<k → k<2^d → a (B/2+k)=p*a k)
    (j w : ℕ) (hj : 1≤j) (hw : w<2^j) :
    scanDeficit (2*p*dyadicEndpoint (j+d))
      (boundaryListRow p (a (B/2+2^d)) (j+d) w) =
      focusingDeficit (2^j*(B/2+2^d)+w) := by
  rw [seed_boundaryListRow_correct hs hprefix j w hw,
    ← seed_right_deficit hs hprefix j hj,
    scanDeficit_valuesFrom _ _ (by positivity)]
  congr 1

#print axioms seed_right_deficit
#print axioms scanDeficit_seed_boundary
end A109671Research
