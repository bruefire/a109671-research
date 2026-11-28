import Streaming

/-! Propagation of a longer finite seed prefix, and the endpoint formula
at the right edge of the resulting scaled blocks. -/
namespace A109671Research
open OeisA109671

theorem seed_block_of_prefix {p B K : ℕ} (hs : Seed p B)
    (hprefix : ∀ k, 0<k → k<K → a (B/2+k)=p*a k) (j : ℕ) :
    ∀ k, 0<k → k<2^j*K → a (2^j*(B/2)+k)=p*a k := by
  have hp := seed_pos hs
  induction j with
  | zero => simpa using hprefix
  | succ j ih =>
    have hshift : 2^(j+1)*(B/2)=2*(2^j*(B/2)) := by ring
    have hsize : 2^(j+1)*K=2*(2^j*K) := by ring
    intro k
    induction k using Nat.strong_induction_on with
    | h k ik =>
      intro hk htop
      by_cases hk1 : k=1
      · subst k
        rw [seed_shift_one hs,one,mul_one]
      have hhalf : k/2<2^j*K := by rw [hsize] at htop; omega
      by_cases he : k%2=0
      · have hk2 : k=2*(k/2) := by omega
        have heq : 2^(j+1)*(B/2)+k=2*(2^j*(B/2)+k/2) := by
          rw [hshift]
          omega
        rw [heq,even,ih (k/2) (by omega) hhalf]
        exact congrArg (fun x ↦ p*x) ((congrArg a hk2).trans (even _)).symm
      · have hk2 : k=2*(k/2)+1 := by omega
        have heq : 2^(j+1)*(B/2)+k=2*(2^j*(B/2)+k/2)+1 := by
          rw [hshift]
          omega
        have hpre : 2*(2^j*(B/2)+k/2)-1=2^(j+1)*(B/2)+(k-2) := by
          rw [hshift]
          omega
        have hsmall := ik (k-2) (by omega) (by omega) (by omega)
        have hmid := ih (k/2) (by omega) hhalf
        have hkm : k-2=2*(k/2)-1 := by omega
        have ho := odd (k/2) (by omega)
        rw [← hk2] at ho
        rw [heq,odd _ (by omega),hpre,hsmall,hmid,hkm,ho,step_scale p _ _ hp]

theorem seed_right_endpoint {p B d : ℕ} (hs : Seed p B)
    (hprefix : ∀ k, 0<k → k<2^d → a (B/2+k)=p*a k)
    (j : ℕ) (hjd : 0<j+d) :
    a (2^j*(B/2+2^d)-1)=p*a (2^(j+d)-1) := by
  have hp : 1≤2^(j+d) := Nat.one_le_pow _ 2 (by omega)
  have hpos : 1<2^(j+d) := one_lt_pow₀ (by omega) (by omega)
  have h := seed_block_of_prefix hs hprefix j (2^(j+d)-1) (by omega)
    (by rw [← pow_add]; omega)
  have he : 2^j*(B/2)+(2^(j+d)-1)=2^j*(B/2+2^d)-1 := by
    rw [pow_add] at hp ⊢
    rw [mul_add]
    omega
  rwa [he] at h

def boundaryListRow (p b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [b]
  | m+1, w => (b :: expandOdd (p*dyadicEndpoint (m+1))
      (boundaryListRow p b m (w/2))).take (w+1)

lemma boundaryListRow_zero (p b m : ℕ) : boundaryListRow p b m 0 = [b] := by
  cases m <;> simp [boundaryListRow]

theorem seed_boundaryListRow_correct {p B d : ℕ} (hs : Seed p B)
    (hprefix : ∀ k, 0<k → k<2^d → a (B/2+k)=p*a k)
    (j w : ℕ) (hw : w<2^j) :
    boundaryListRow p (a (B/2+2^d)) (j+d) w =
      valuesFrom (2^j*(B/2+2^d)) (w+1) := by
  induction j generalizing w with
  | zero =>
    have hw0 : w=0 := by norm_num at hw; omega
    subst w
    simp [boundaryListRow_zero,valuesFrom]
  | succ j ih =>
    let U := B/2+2^d
    have hU : 0<U := by dsimp [U]; positivity
    have hwidth : w/2<2^j := by rw [pow_succ] at hw; omega
    have hp : 0<2^j*U := by positivity
    have he : 2^(j+1)*U=2*(2^j*U) := by ring
    have hpow : j+1+d=(j+d)+1 := by omega
    have hend := seed_right_endpoint hs hprefix (j+1) (by omega)
    have hend' : p*dyadicEndpoint ((j+d)+1)=a (2*(2^j*U)-1) := by
      rw [dyadicEndpoint_correct _ (by omega),← hpow]
      simpa [U,he] using hend.symm
    have hb : a (2*(2^j*U))=a U := by rw [← he,even_pow]
    change boundaryListRow p (a U) (j+1+d) w = valuesFrom (2^(j+1)*U) (w+1)
    rw [hpow,boundaryListRow,ih _ hwidth,hend',he,expandOdd_valuesFrom _ _ hp]
    have hlen : 2*(w/2+1)-1+1=2*(w/2+1) := by omega
    have hv : a U :: valuesFrom (2*(2^j*U)+1) (2*(w/2+1)-1) =
        valuesFrom (2*(2^j*U)) (2*(w/2+1)) := by
      conv_rhs => rw [← hlen]
      simp only [valuesFrom,hb]
    rw [hv,take_valuesFrom _ _ _ (by omega)]

#print axioms seed_right_endpoint
#print axioms seed_boundaryListRow_correct
end A109671Research
