import BoundaryDeficit

/-! A finite certificate interface for chaining seed constructions.
Only the finite computations in each edge remain to be supplied. -/
namespace A109671Research
open OeisA109671

def BoundaryType (p b d : ℕ) : Prop :=
  ∃ B : ℕ, Seed p B ∧
    (∀ t, 0<t → t<2^d → a (B/2+t)=p*a t) ∧ a (B/2+2^d)=b

theorem boundaryType_three : BoundaryType 3 1 1 := by
  refine ⟨12,seed_three,?_,?_⟩
  · intro t ht htop
    simpa using seed_block seed_three 0 t ht htop
  · norm_num [v_8]

def EdgeChecks (p b d j k q b' d' : ℕ) : Prop :=
  let w := k+2^(d'+1)
  let row := boundaryListRow p b (j+d) w
  scanDeficit (2*p*dyadicEndpoint (j+d)) (row.take k)=2 ∧
  row.getD k 0+1=q ∧ row.getD (k+2) 0=q ∧
  (∀ t : Fin (2^d'), 0<t.val → row.getD (k+2*t.val) 0=q*a t.val) ∧
  row.getD w 0=b'

theorem boundaryType_step {p b d j k q b' d' : ℕ}
    (hparent : BoundaryType p b d) (hj : 1≤j) (hk : 0<k)
    (hwidth : k+2^(d'+1)<2^j)
    (hk2 : k%2=0) (hk3 : (2^(j+d)+k)%3=0)
    (hcheck : EdgeChecks p b d j k q b' d') : BoundaryType q b' d' := by
  obtain ⟨B,hs,hprefix,hbase⟩ := hparent
  let C := 2^j*(B/2+2^d)
  let w := k+2^(d'+1)
  let row := boundaryListRow p b (j+d) w
  have hC : 0<C := by dsimp [C]; positivity
  have hrow : row=valuesFrom C (w+1) := by
    dsimp [row,C]
    rw [← hbase]
    exact seed_boundaryListRow_correct hs hprefix j w hwidth
  have hf : ∀ t, t≤w → row.getD t 0=a (C+t) := by
    intro t ht
    rw [hrow,getD_valuesFrom _ _ _ (by omega)]
  rcases hcheck with ⟨hD,hq,hq2,hpre,hb'⟩
  change scanDeficit (2*p*dyadicEndpoint (j+d)) (row.take k)=2 at hD
  have hstart := seed_right_deficit hs hprefix j hj
  change focusingDeficit (C-1)=2*p*dyadicEndpoint (j+d) at hstart
  have htake : k≤w+1 := le_trans (Nat.le_add_right k (2^(d'+1))) (Nat.le_succ _)
  rw [hrow,take_valuesFrom _ _ _ htake,← hstart,
    scanDeficit_valuesFrom C k hC] at hD
  have hB6 : B%6=0 := hs.2.1
  have hhalf3 : (B/2)%3=0 := by omega
  have hC2 : C%2=0 := by
    dsimp [C]
    have he : j=(j-1)+1 := by omega
    rw [he,pow_succ]
    simp [Nat.mul_mod]
  have hC3 : C%3=2^(j+d)%3 := by
    dsimp [C]
    simp [Nat.mul_mod,Nat.add_mod,hhalf3,pow_add]
  have hN6 : (C+k)%6=0 := by
    have hN2 : (C+k)%2=0 := by simp [Nat.add_mod,hC2,hk2]
    have hN3 : (C+k)%3=0 := by rw [Nat.add_mod,hC3,← Nat.add_mod]; exact hk3
    omega
  have hpow : 2≤2^(d'+1) := by rw [pow_succ]; have := Nat.one_le_pow d' 2 (by omega); omega
  change row.getD k 0+1=q at hq
  change row.getD (k+2) 0=q at hq2
  rw [hf k (by dsimp [w]; omega)] at hq
  rw [hf (k+2) (by dsimp [w]; omega)] at hq2
  have hsnew : Seed q (C+k) := by
    refine ⟨by omega,hN6,?_,hq,?_⟩
    · have he : C+k-1+1=C+k := by omega
      rw [← he]
      exact (focus_iff_deficit (C+k-1)).mpr (by omega)
    · simpa [Nat.add_assoc] using hq2
  have hhalve : ∀ t, a ((C+k)/2+t)=a (C+k+2*t) := by
    intro t
    have he : C+k+2*t=2*((C+k)/2+t) := by omega
    rw [he,even]
  refine ⟨C+k,hsnew,?_,?_⟩
  · intro t ht htop
    have hh := hpre ⟨t,htop⟩ ht
    change row.getD (k+2*t) 0=q*a t at hh
    rw [hf (k+2*t) (by dsimp [w]; rw [pow_succ]; omega)] at hh
    rw [hhalve]
    simpa [Nat.add_assoc] using hh
  · change row.getD w 0=b' at hb'
    rw [hf w le_rfl] at hb'
    rw [hhalve]
    simpa [w,pow_succ,Nat.mul_comm,Nat.add_assoc] using hb'

#print axioms boundaryType_step

theorem BoundaryType.attains {p b d : ℕ} (h : BoundaryType p b d)
    (j w : ℕ) (hw : w<2^j) :
    ∃ n, 0<n ∧ a n=(boundaryListRow p b (j+d) w).getD w 0 := by
  obtain ⟨B,hs,hprefix,hbase⟩ := h
  let C := 2^j*(B/2+2^d)
  have hC : 0<C := by dsimp [C]; positivity
  have hrow := seed_boundaryListRow_correct hs hprefix j w hw
  rw [hbase] at hrow
  refine ⟨C+w,by omega,?_⟩
  rw [hrow,getD_valuesFrom _ _ _ (by omega)]

#print axioms BoundaryType.attains
end A109671Research
