import Dyadic

/-! A streaming list evaluator for dyadic prefixes. Unlike repeated array
prefix expansion, its kernel reduction does not revisit every earlier prefix. -/
namespace A109671Research
open OeisA109671

def valuesFrom (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | len+1 => a n :: valuesFrom (n+1) len

lemma take_valuesFrom (n len t : ℕ) (ht : t≤len) :
    (valuesFrom n len).take t = valuesFrom n t := by
  induction len generalizing n t with
  | zero => have ht0 : t=0 := by omega
            subst t
            rfl
  | succ len ih =>
    cases t with
    | zero => rfl
    | succ t => simp [valuesFrom, ih (n+1) t (by omega)]

lemma getD_valuesFrom (n len k : ℕ) (hk : k<len) :
    (valuesFrom n len).getD k 0 = a (n+k) := by
  induction len generalizing n k with
  | zero => omega
  | succ len ih =>
    cases k with
    | zero => simp [valuesFrom]
    | succ k => simpa [valuesFrom, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (n+1) k (by omega)

def expandOdd (previous : ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs =>
    let y := greedyStep previous x
    y :: match xs with
      | [] => []
      | z::_ => z :: expandOdd y xs

theorem expandOdd_valuesFrom (n len : ℕ) (hn : 0<n) :
    expandOdd (a (2*n-1)) (valuesFrom n len) = valuesFrom (2*n+1) (2*len-1) := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih =>
    have hy : greedyStep (a (2*n-1)) (a n) = a (2*n+1) := (odd n hn).symm
    cases len with
    | zero => simp [valuesFrom, expandOdd, hy]
    | succ len =>
      have hi : 2*(n+1)-1=2*n+1 := by omega
      have ih' := ih (n+1) (by omega)
      rw [hi] at ih'
      simp only [valuesFrom, expandOdd, hy]
      change a (2*n+1) :: a (n+1) ::
        expandOdd (a (2*n+1)) (valuesFrom (n+1) (len+1)) = _
      rw [ih']
      have hl : 2*(len+1+1)-1 = (2*(len+1)-1)+2 := by omega
      rw [hl]
      simp only [valuesFrom]
      have he : a (2*n+1+1)=a (n+1) := by
        convert even (n+1) using 1
        congr 1
      rw [he]
      congr 2

def dyadicListRow : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | m+1, w => (1 :: expandOdd (dyadicEndpoint (m+1)) (dyadicListRow m (w/2))).take (w+1)

theorem dyadicListRow_correct (m w : ℕ) (hw : w<2^m) :
    dyadicListRow m w = valuesFrom (2^m) (w+1) := by
  induction m generalizing w with
  | zero =>
    have hw0 : w=0 := by norm_num at hw; omega
    subst w
    simp [dyadicListRow,valuesFrom,one]
  | succ m ih =>
    have hwidth : w/2<2^m := by rw [pow_succ] at hw; omega
    have hp : 0<2^m := pow_pos (by omega) _
    have he : 2^(m+1)=2*(2^m) := by rw [pow_succ]; omega
    rw [dyadicListRow, ih _ hwidth, dyadicEndpoint_correct _ (by omega), he,
      expandOdd_valuesFrom _ _ hp]
    have hb : a (2*2^m)=1 := by
      rw [even]
      simpa [one] using even_pow m 1
    have hlen : 2*(w/2+1)-1+1=2*(w/2+1) := by omega
    have hv : a (2*2^m) :: valuesFrom (2*2^m+1) (2*(w/2+1)-1) =
        valuesFrom (2*2^m) (2*(w/2+1)) := by
      conv_rhs => rw [← hlen]
      rfl
    rw [hb] at hv
    rw [hv, take_valuesFrom _ _ _ (by omega)]

theorem dyadicListRow_value (m w : ℕ) (hw : w<2^m) :
    (dyadicListRow m w).getD w 0 = a (2^m+w) := by
  rw [dyadicListRow_correct m w hw, getD_valuesFrom _ _ _ (by omega)]

#print axioms dyadicListRow_value
end A109671Research
