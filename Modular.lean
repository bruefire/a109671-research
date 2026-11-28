import Deficit
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Multiplicity

/-! Modular coverage at powers of two. Exact equality with every positive
integer is a separate, still unproved assertion. -/
namespace A109671Research
open OeisA109671

theorem units_two_pow_generated (e : ℕ) (u : (ZMod (2^(e+2)))ˣ) :
    ∃ i j : ℕ, (u : ZMod (2^(e+2)))=3^i*5^j := by
  let u3 : (ZMod (2^(e+2)))ˣ := ZMod.unitOfCoprime 3 ((by decide : Nat.Coprime 3 2).pow_right _)
  let u5 : (ZMod (2^(e+2)))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
  let f : Fin 2 × Fin (2^e) → (ZMod (2^(e+2)))ˣ := fun x ↦ u3^x.1.val*u5^x.2.val
  have horder : orderOf u5=2^e := by
    rw [← orderOf_units]
    simpa [u5] using ZMod.orderOf_five e
  have hf : Function.Injective f := by
    rintro ⟨i,k⟩ ⟨i',k'⟩ h
    have hring := congrArg (fun v : (ZMod (2^(e+2)))ˣ ↦ (v : ZMod (2^(e+2)))) h
    change (3 : ZMod (2^(e+2)))^i.val*5^k.val=3^i'.val*5^k'.val at hring
    have hdvd : 4 ∣ 2^(e+2) := by
      change 2^2 ∣ 2^(e+2)
      exact pow_dvd_pow _ (by omega)
    have hmod : (3 : ZMod 4)^i.val*5^k.val=3^i'.val*5^k'.val := by
      simpa only [map_mul,map_pow,map_ofNat] using congrArg (ZMod.castHom hdvd (ZMod 4)) hring
    rw [show (5 : ZMod 4)=1 by decide] at hmod
    simp only [one_pow,mul_one] at hmod
    have hii : i=i' := by
      fin_cases i <;> fin_cases i' <;> norm_num at hmod ⊢
      · exact (by decide : (1 : ZMod 4)≠3) hmod
      · exact (by decide : (3 : ZMod 4)≠1) hmod
    subst i'
    change u3^i.val*u5^k.val=u3^i.val*u5^k'.val at h
    have hkk : k.val=k'.val := pow_injOn_Iio_orderOf
      (by simp [horder]) (by simp [horder]) (mul_left_cancel h)
    exact Prod.ext rfl (Fin.ext hkk)
  have hcard : Fintype.card (Fin 2 × Fin (2^e))=Fintype.card (ZMod (2^(e+2)))ˣ := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp [pow_succ,Nat.mul_comm]
  obtain ⟨⟨i,j⟩,hij⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩).2 u
  refine ⟨i.val,j.val,?_⟩
  have h := congrArg (fun v : (ZMod (2^(e+2)))ˣ ↦ (v : ZMod (2^(e+2)))) hij
  simpa [f,u3,u5] using h.symm

theorem odd_multiplier_mod_two_pow (e x y : ℕ) (hx : Odd x) (hy : Odd y) :
    ∃ i j : ℕ, x*3^i*5^j ≡ y [MOD 2^e] := by
  let ux : (ZMod (2^(e+2)))ˣ := ZMod.unitOfCoprime x ((Nat.coprime_two_right.mpr hx).pow_right _)
  let uy : (ZMod (2^(e+2)))ˣ := ZMod.unitOfCoprime y ((Nat.coprime_two_right.mpr hy).pow_right _)
  obtain ⟨i,j,hij⟩ := units_two_pow_generated e (ux⁻¹*uy)
  refine ⟨i,j,?_⟩
  have heq : ((x*3^i*5^j : ℕ) : ZMod (2^(e+2)))=(y : ℕ) := by
    have h := congrArg (fun v : ZMod (2^(e+2)) ↦ (ux : ZMod (2^(e+2)))*v) hij
    simp only [← Units.val_mul,mul_inv_cancel_left] at h
    simpa [ux,uy,mul_assoc] using h.symm
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp heq
  exact hmod.of_dvd (pow_dvd_pow _ (by omega))

#print axioms units_two_pow_generated
#print axioms odd_multiplier_mod_two_pow

lemma three_power_sub_one_attained (r : ℕ) (hr : 0<r) :
    ∃ n : ℕ, 0<n ∧ a n=3^r-1 := by
  refine ⟨2^(2*r+1)+1,by positivity,?_⟩
  have h := odd (2^(2*r)) (by positivity)
  have he : 2*2^(2*r)=2^(2*r+1) := by ring
  have hb : a (2^(2*r))=1 := by simpa [one] using even_pow (2*r) 1
  have h3 : 1<3^r := one_lt_pow₀ (by omega) (by omega)
  rw [he,dyadic_endpoint_odd,hb,if_pos h3] at h
  exact h

/-- Every finite 2-adic order occurs. This asserts an odd cofactor,
not that the value is exactly a power of two. -/
theorem every_two_adic_order (t : ℕ) :
    ∃ n c : ℕ, 0<n ∧ Odd c ∧ a n=2^t*c := by
  by_cases ht : t<3
  · interval_cases t
    · exact ⟨1,1,by omega,by decide,by simp [one]⟩
    · exact ⟨3,1,by omega,by decide,by simp [v_3]⟩
    · have h4 : a 39=4 := by
        have h := dyadicListRow_value 5 7 (by norm_num)
        have hc : (dyadicListRow 5 7).getD 7 0=4 := by decide +kernel
        norm_num at h
        exact h.symm.trans hc
      exact ⟨39,1,by omega,by decide,by simpa using h4⟩
  · let r := 2^(t-2)
    have hr : 0<r := by dsimp [r]; positivity
    have hre : Even r := by
      refine ⟨2^(t-3),?_⟩
      dsimp [r]
      rw [show t-2=(t-3)+1 by omega,pow_succ]
      omega
    have hval : padicValNat 2 (3^r-1)=t := by
      have h := padicValNat.pow_two_sub_one (x := 3) (n := r)
        (by omega) (by decide) (by omega) hre
      have h4 : padicValNat 2 4=2 := by
        change padicValNat 2 (2^2)=2
        exact padicValNat.prime_pow 2
      have h2 : padicValNat 2 2=1 := padicValNat_self
      have hpow : padicValNat 2 r=t-2 := by dsimp [r]; exact padicValNat.prime_pow _
      norm_num only at h
      rw [h4,h2,hpow] at h
      omega
    have hpositive : 0<3^r-1 := by
      have h3 : 1<3^r := one_lt_pow₀ (by omega) (by omega)
      omega
    obtain ⟨s,c,hc,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hpositive)
    have hc0 : c≠0 := by intro hh; subst c; norm_num at hc
    have hs : s=t := by
      rw [he,padicValNat.mul (by positivity) hc0,padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hc.not_two_dvd_nat,add_zero] at hval
      exact hval
    obtain ⟨n,hn,ha⟩ := three_power_sub_one_attained r hr
    exact ⟨n,c,hn,hc,by rw [ha,he,hs]⟩

lemma seed_mul_power {p B : ℕ} (hs : Seed p B) (e : ℕ) {n : ℕ} (hn : 0<n) :
    ∃ k : ℕ, 0<k ∧ a k=p^e*a n := by
  induction e with
  | zero => exact ⟨n,hn,by simp⟩
  | succ e ih =>
    obtain ⟨k,hk,ha⟩ := ih
    obtain ⟨l,hl,hb⟩ := seed_mul hs hk
    refine ⟨l,hl,?_⟩
    rw [hb,ha,pow_succ]
    ring

lemma attained_mul_three_five {n : ℕ} (hn : 0<n) (i j : ℕ) :
    ∃ k : ℕ, 0<k ∧ a k=a n*3^i*5^j := by
  obtain ⟨k,hk,ha⟩ := seed_mul_power seed_three i hn
  obtain ⟨l,hl,hb⟩ := seed_mul_power seed_five j hk
  refine ⟨l,hl,?_⟩
  rw [hb,ha]
  ring

/-- All residue classes occur modulo every power of two. This is weaker
than exact surjectivity onto the positive integers. -/
theorem surjective_mod_two_power (e m : ℕ) :
    ∃ n : ℕ, 0<n ∧ a n ≡ m [MOD 2^e] := by
  by_cases hm : m=0
  · subst m
    obtain ⟨n,c,hn,hc,ha⟩ := every_two_adic_order e
    refine ⟨n,hn,?_⟩
    rw [ha]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  · obtain ⟨t,y,hy,hmul⟩ := Nat.exists_eq_two_pow_mul_odd hm
    obtain ⟨n,x,hn,hx,ha⟩ := every_two_adic_order t
    obtain ⟨i,j,hmod⟩ := odd_multiplier_mod_two_pow e x y hx hy
    obtain ⟨k,hk,hak⟩ := attained_mul_three_five hn i j
    refine ⟨k,hk,?_⟩
    have h := hmod.mul_left (2^t)
    rw [hak,ha,hmul]
    simpa [mul_assoc] using h

#print axioms every_two_adic_order
#print axioms surjective_mod_two_power
end A109671Research
