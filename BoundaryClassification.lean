import BoundaryCriterion

/-! Local restrictions on focusing boundaries. These do not prove boundary coverage. -/
namespace A109671Research
open OeisA109671 Finset

lemma focus_two_back (N : ℕ) (hN : 2<N) (hf : Focus N) : a (N-2)=1 := by
  have hlast := focus_last N (by omega) hf
  have h := hf (N-2) (by omega) (by omega)
  rw [show N-2+1=N-1 by omega,split_sum (N-1) N (by omega),
    show N-1+1=N by omega,Ico_self,sum_empty,add_zero,hlast] at h
  have hp := pos (N-2) (by omega)
  omega

lemma focus_mod_three (N : ℕ) (hN : 2<N) (hf : Focus N) : N%3=0 := by
  have hlast := focus_last N (by omega) hf
  have hsecond := focus_two_back N hN hf
  have hp := parity (N-1) (by omega)
  have hq := parity (N-2) (by omega)
  rw [hlast] at hp
  rw [hsecond] at hq
  split_ifs at hp hq
  omega

/-- The fourth value before an even focusing endpoint must also be one. -/
theorem focus_four_back (N : ℕ) (hN : 6≤N) (he : N%2=0) (hf : Focus N) :
    a (N-4)=1 := by
  have hlast := focus_last N (by omega) hf
  have hsecond := focus_two_back N (by omega) hf
  have hthird : a (N-3)=2 := by
    have h := even_boundary_next (N-2) (by omega) (by omega)
    rw [show N-2+1=N-1 by omega,show N-2-1=N-3 by omega,hlast,hsecond] at h
    have hp := pos (N-3) (by omega)
    unfold greedyStep at h
    split_ifs at h <;> omega
  have htail : (∑ i ∈ Ico (N-3) N, a i)=4 := by
    rw [split_sum (N-3) N (by omega),show N-3+1=N-2 by omega,
      split_sum (N-2) N (by omega),show N-2+1=N-1 by omega,
      split_sum (N-1) N (by omega),show N-1+1=N by omega,
      Ico_self,sum_empty,hthird,hsecond,hlast]
    norm_num
  have hfour := hf (N-4) (by omega) (by omega)
  rw [show N-4+1=N-3 by omega,htail] at hfour
  have hpar := parity (N-4) (by omega)
  have hN3 := focus_mod_three N (by omega) hf
  rw [if_neg (show (N-4)%3≠0 by omega)] at hpar
  have hp := pos (N-4) (by omega)
  have hcases : a (N-4)=1 ∨ a (N-4)=3 := by omega
  rcases hcases with h | h
  · exact h
  · have hfifth : a (N-5)=5 := by
      have hr := even_boundary_next (N-4) (by omega) (by omega)
      rw [show N-4+1=N-3 by omega,show N-4-1=N-5 by omega,hthird,h] at hr
      unfold greedyStep at hr
      split_ifs at hr <;> omega
    have hbad := hf (N-5) (by omega) (by omega)
    rw [show N-5+1=N-4 by omega,split_sum (N-4) N (by omega),
      show N-4+1=N-3 by omega,htail,hfifth,h] at hbad
    omega

theorem seed_boundary_double_sub_one_of_mod_four {p B : ℕ} (hs : Seed p B)
    (hB4 : B%4=2) : a (B+4)=2*p-1 := by
  have hB6 : B%6=0 := hs.2.1
  have hB : 0<B := hs.1
  have hp : a B+1=p := hs.2.2.2.1
  have hnext : a (B+2)=p := hs.2.2.2.2
  have hhalf : a (B/2)+1=p := by
    have he : 2*(B/2)=B := by omega
    rw [← he,even] at hp
    exact hp
  have hhalfnext : a (B/2+1)=p := by
    have he : 2*(B/2+1)=B+2 := by omega
    rw [← he,even] at hnext
    exact hnext
  have h := even_boundary_next (B/2+1) (by omega) (by omega)
  rw [show B/2+1-1=B/2 by omega,hhalfnext] at h
  have he : B+4=2*(B/2+1+1) := by omega
  rw [he,even,h]
  unfold greedyStep
  split_ifs <;> omega

theorem seed_boundary_self_of_eight_dvd {p B : ℕ} (hs : Seed p B)
    (hB8 : B%8=0) : a (B+4)=p := by
  have hB6 : B%6=0 := hs.2.1
  have hB : 0<B := hs.1
  have hfour := focus_four_back B (by omega) (by omega) hs.2.2.1
  have hscale : ∀ t : ℕ, a (4*t)=a t := by
    intro t
    simpa using even_pow 2 t
  have hprev : a (B/4-1)=1 := by
    have he : B-4=4*(B/4-1) := by omega
    rwa [he,hscale] at hfour
  have hp : a (B/4)+1=p := by
    have he : B=4*(B/4) := by omega
    have h:=hs.2.2.2.1
    rw [he,hscale] at h
    omega
  have h := even_boundary_next (B/4) (by omega) (by omega)
  rw [hprev] at h
  have he : B+4=4*(B/4+1) := by omega
  rw [he,hscale,h]
  have hpos := pos (B/4) (by omega)
  unfold greedyStep
  split_ifs <;> omega

theorem seed_three_boundary_five_of_mod_four {B : ℕ} (hs : Seed 3 B)
    (hB4 : B%4=2) : a (B+4)=5 := by
  simpa using seed_boundary_double_sub_one_of_mod_four hs hB4

theorem seed_three_boundary_three_of_eight_dvd {B : ℕ} (hs : Seed 3 B)
    (hB8 : B%8=0) : a (B+4)=3 := seed_boundary_self_of_eight_dvd hs hB8

/-- Only the residue class 12 modulo 24 can supply a right boundary value
other than the two values forced by the seed parameter. -/
theorem seed_nonexceptional_boundary {p B b : ℕ} (hs : Seed p B)
    (hb : a (B+4)=b) (hbp : b≠p) (hbdouble : b≠2*p-1) : B%24=12 := by
  have hB6 : B%6=0 := hs.2.1
  have h4 : B%4≠2 := by
    intro h
    have he:=seed_boundary_double_sub_one_of_mod_four hs h
    omega
  have h8 : B%8≠0 := by
    intro h
    have he:=seed_boundary_self_of_eight_dvd hs h
    omega
  omega

/-- Every nonexceptional right-hand value of a 3-seed has a boundary at 12 modulo 24. -/
theorem seed_three_nonexceptional_boundary {B b : ℕ} (hs : Seed 3 B)
    (hb : a (B+4)=b) (hb3 : b≠3) (hb5 : b≠5) : B%24=12 := by
  exact seed_nonexceptional_boundary hs hb hb3 (by simpa using hb5)

#print axioms focus_four_back
#print axioms seed_nonexceptional_boundary
#print axioms seed_three_nonexceptional_boundary
end A109671Research
