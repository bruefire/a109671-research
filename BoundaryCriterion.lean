import Boundary

/-! An alternative conditional surjectivity criterion involving only
3-seeds and their right-hand boundary values. The hypothesis is unproved. -/
namespace A109671Research
open OeisA109671

lemma even_boundary_next (C : ℕ) (hC : 0<C) (he : C%2=0) :
    a (C+1)=greedyStep (a (C-1)) (a C) := by
  have hhalf : C=2*(C/2) := by omega
  have ha : a (C/2)=a C := by rw [hhalf,even]; congr 1; omega
  have h := odd (C/2) (by omega)
  rw [← hhalf,ha] at h
  exact h

lemma seed_prefix_two {p B : ℕ} (hs : Seed p B) :
    ∀ k, 0<k → k<2^1 → a (B/2+k)=p*a k := by
  intro k hk htop
  simpa using seed_block hs 0 k hk htop

theorem three_boundary_difference {B b : ℕ} (hs : Seed 3 B)
    (hb : a (B+4)=b) (j : ℕ) (hj : 1≤j)
    (hlt : b<3*dyadicEndpoint (j+1)) :
    ∃ n, 0<n ∧ a n=3*dyadicEndpoint (j+1)-b := by
  let U := B/2+2
  let C := 2^j*U
  have hU : 0<U := by dsimp [U]; omega
  have hC : 0<C := by dsimp [C]; positivity
  have he : C%2=0 := by
    have hj' : j=(j-1)+1 := by omega
    dsimp [C]
    rw [hj',pow_succ]
    simp [Nat.mul_mod]
  have hB : B%2=0 := by obtain ⟨_,h6,_,_,_⟩ := hs; omega
  have hUval : a U=b := by
    have heq : 2*U=B+4 := by dsimp [U]; omega
    rw [← heq,even] at hb
    exact hb
  have hbase : a C=b := by dsimp [C]; rw [even_pow,hUval]
  have hprev : a (C-1)=3*dyadicEndpoint (j+1) := by
    have h := seed_right_endpoint hs (seed_prefix_two hs) j (by omega)
    simpa [C,U,dyadicEndpoint_correct (j+1) (by omega)] using h
  refine ⟨C+1,by omega,?_⟩
  rw [even_boundary_next C hC he,hprev,hbase,greedyStep,if_pos hlt]

/-- This fixed-prime boundary-coverage property is a sufficient condition
for the original conjecture. It is NOT proved here. -/
def ThreeBoundaryCoverage : Prop :=
  ∀ b : ℕ, 0<b → b%2=1 → b%3≠0 → ∃ B : ℕ, Seed 3 B ∧ a (B+4)=b

theorem not_dvd_three_attained_of_boundary_coverage (hcover : ThreeBoundaryCoverage)
    (M : ℕ) (hM : 0<M) (hM3 : M%3≠0) : ∃ n, 0<n ∧ a n=M := by
  let P := 3^(M+2)
  have hP : M<P := by
    have h2 := Nat.lt_two_pow_self (n := M+2)
    have h23 : 2^(M+2) ≤ 3^(M+2) := Nat.pow_le_pow_left (by omega) _
    dsimp [P]
    omega
  have hP2 : P%2=1 := by dsimp [P]; norm_num [Nat.pow_mod]
  have hP3 : P%3=0 := by dsimp [P]; rw [pow_succ]; omega
  by_cases hMe : M%2=0
  · let b := P-M
    have hbpos : 0<b := by dsimp [b]; omega
    have hb2 : b%2=1 := by dsimp [b]; omega
    have hb3 : b%3≠0 := by dsimp [b]; omega
    obtain ⟨B,hs,hb⟩ := hcover b hbpos hb2 hb3
    have hA : 3*dyadicEndpoint (2*(M+1)+1)=P := by
      rw [dyadicEndpoint_correct _ (by omega),dyadic_endpoint_odd]
      dsimp [P]
      rw [show M+2=(M+1)+1 by omega,pow_succ]
      omega
    obtain ⟨n,hn,ha⟩ := three_boundary_difference hs hb (2*(M+1)) (by omega)
      (by rw [hA]; dsimp [b]; omega)
    rw [hA] at ha
    refine ⟨n,hn,?_⟩
    rw [ha]
    dsimp [b]
    omega
  · let b := 2*P-M
    have hbpos : 0<b := by dsimp [b]; omega
    have hb2 : b%2=1 := by dsimp [b]; omega
    have hb3 : b%3≠0 := by dsimp [b]; omega
    obtain ⟨B,hs,hb⟩ := hcover b hbpos hb2 hb3
    have hA : 3*dyadicEndpoint (2*(M+1)+1+1)=2*P := by
      rw [show 2*(M+1)+1+1=2*(M+1)+2 by omega,
        dyadicEndpoint_correct _ (by omega),dyadic_endpoint_even]
      dsimp [P]
      rw [show M+2=(M+1)+1 by omega,pow_succ]
      ring
    obtain ⟨n,hn,ha⟩ := three_boundary_difference hs hb (2*(M+1)+1) (by omega)
      (by rw [hA]; dsimp [b]; omega)
    rw [hA] at ha
    refine ⟨n,hn,?_⟩
    rw [ha]
    dsimp [b]
    omega

theorem surjective_of_three_boundary_coverage (hcover : ThreeBoundaryCoverage) :
    ∀ M : ℕ, 0<M → ∃ n, 0<n ∧ a n=M := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro hM
    by_cases hM3 : M%3=0
    · have hdiv : 0<M/3 := by omega
      obtain ⟨n,hn,ha⟩ := ih (M/3) (by omega) hdiv
      obtain ⟨k,hk,hak⟩ := seed_mul seed_three hn
      exact ⟨k,hk,by rw [hak,ha]; omega⟩
    · exact not_dvd_three_attained_of_boundary_coverage hcover M hM hM3

#print axioms surjective_of_three_boundary_coverage
end A109671Research
