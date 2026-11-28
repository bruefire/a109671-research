import Dyadic

/-! Eventual affine behavior along fixed offsets from powers of four.
The working results here are independent of the surjectivity conjecture. -/

namespace A109671Research
open OeisA109671

/-- An eventual affine expression in `3^r`, with integral constant term of
specified parity. This definition does not assert a uniform threshold. -/
def EventualAffine (f : ℕ → ℕ) (p : ℤ) : Prop :=
  ∃ q : ℚ, ∃ b : ℤ, b%2=p%2 ∧ ∃ R : ℕ,
    ∀ r, R ≤ r → (f r : ℚ) = q*3^r+b

lemma affine_eventual_compare (q t : ℚ) (b c : ℤ) :
    ∃ R : ℕ, (∀ r, R ≤ r → t*3^r+c < q*3^r+b) ∨
      (∀ r, R ≤ r → q*3^r+b ≤ t*3^r+c) := by
  rcases lt_trichotomy q t with hlt | heq | hgt
  · obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt
      (((b:ℚ)-c)/(t-q)) (show (1:ℚ)<3 by norm_num)
    refine ⟨R, Or.inr ?_⟩
    intro r hr
    have hp : (3:ℚ)^R ≤ 3^r := pow_le_pow_right₀ (by norm_num) hr
    have hd : 0 < t-q := by linarith
    have h := (div_lt_iff₀ hd).mp (lt_of_lt_of_le hR hp)
    nlinarith
  · subst t
    by_cases hbc : c < b
    · refine ⟨0, Or.inl ?_⟩
      intro r hr
      have hbc' : (c:ℚ) < b := by exact_mod_cast hbc
      linarith
    · refine ⟨0, Or.inr ?_⟩
      intro r hr
      have hbc' : (b:ℚ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
      linarith
  · obtain ⟨R, hR⟩ := pow_unbounded_of_one_lt
      (((c:ℚ)-b)/(q-t)) (show (1:ℚ)<3 by norm_num)
    refine ⟨R, Or.inl ?_⟩
    intro r hr
    have hp : (3:ℚ)^R ≤ 3^r := pow_le_pow_right₀ (by norm_num) hr
    have hd : 0 < q-t := by linarith
    have h := (div_lt_iff₀ hd).mp (lt_of_lt_of_le hR hp)
    nlinarith

lemma EventualAffine.congr {f g : ℕ → ℕ} {p : ℤ} (hf : EventualAffine f p)
    (R : ℕ) (h : ∀ r, R ≤ r → f r = g r) : EventualAffine g p := by
  obtain ⟨q,b,hb,S,hs⟩ := hf
  exact ⟨q,b,hb,max R S,fun r hr ↦ by rw [← h r (by omega)]; exact hs r (by omega)⟩

lemma EventualAffine.parity {f : ℕ → ℕ} {p t : ℤ} (hf : EventualAffine f p)
    (h : p%2=t%2) : EventualAffine f t := by
  obtain ⟨q,b,hb,R,hr⟩ := hf
  exact ⟨q,b,hb.trans h,R,hr⟩

lemma EventualAffine.constant (n : ℕ) : EventualAffine (fun _ ↦ n) n := by
  exact ⟨0,n,rfl,0,fun r hr ↦ by simp⟩

lemma EventualAffine.step {f g : ℕ → ℕ} {p t : ℤ}
    (hf : EventualAffine f p) (hg : EventualAffine g t) :
    EventualAffine (fun r ↦ greedyStep (f r) (g r)) (p+t) := by
  obtain ⟨q,b,hb,R,hf⟩ := hf
  obtain ⟨s,c,hc,S,hg⟩ := hg
  obtain ⟨T,hT | hT⟩ := affine_eventual_compare q s b c
  · refine ⟨q-s,b-c,by omega,max (max R S) T,?_⟩
    intro r hr
    have hf' := hf r (by omega)
    have hg' := hg r (by omega)
    have hT' := hT r (by omega)
    have hlt : g r < f r := by exact_mod_cast (show (g r:ℚ)<f r by linarith)
    change ((if f r > g r then f r-g r else f r+g r : ℕ):ℚ) = _
    rw [if_pos hlt, Nat.cast_sub (by omega), hf', hg']
    push_cast
    ring
  · refine ⟨q+s,b+c,by omega,max (max R S) T,?_⟩
    intro r hr
    have hf' := hf r (by omega)
    have hg' := hg r (by omega)
    have hT' := hT r (by omega)
    have hle : f r ≤ g r := by exact_mod_cast (show (f r:ℚ)≤g r by linarith)
    change ((if f r > g r then f r-g r else f r+g r : ℕ):ℚ) = _
    rw [if_neg (by omega), Nat.cast_add, hf', hg']
    push_cast
    ring

lemma EventualAffine.shift_down {f : ℕ → ℕ} {p : ℤ} (hf : EventualAffine f p) :
    EventualAffine (fun r ↦ f (r-1)) p := by
  obtain ⟨q,b,hb,R,hf⟩ := hf
  refine ⟨q/3,b,hb,R+1,?_⟩
  intro r hr
  rw [hf (r-1) (by omega)]
  have he : r = (r-1)+1 := by omega
  conv_rhs => rw [he, pow_succ]
  ring

#print axioms EventualAffine.step
#print axioms EventualAffine.shift_down

lemma even_shift_odd (C k : ℕ) (hC : 0<C) (he : C%2=0) (hk : k%2=1) :
    a (C+k) = greedyStep (a (C+k-2)) (a (C/2+k/2)) := by
  have hn : C+k = 2*(C/2+k/2)+1 := by omega
  have hp : C+k-2 = 2*(C/2+k/2)-1 := by omega
  rw [hp, hn, odd _ (by omega)]
  rfl

lemma even_shift_even (C k : ℕ) (he : C%2=0) (hk : k%2=0) :
    a (C+k) = a (C/2+k/2) := by
  have hn : C+k = 2*(C/2+k/2) := by omega
  rw [hn, even]

lemma odd_power_half (r : ℕ) : 2^(2*r+1)/2 = 2^(2*r) := by
  rw [pow_succ]
  omega

lemma even_power_half (r : ℕ) (hr : 1≤r) : 2^(2*r)/2 = 2^(2*(r-1)+1) := by
  have he : 2*r = (2*(r-1)+1)+1 := by omega
  rw [he, pow_succ]
  omega

lemma even_power_mod (r : ℕ) (hr : 1≤r) : 2^(2*r)%2=0 := by
  have he : 2*r = (2*r-1)+1 := by omega
  rw [he, pow_succ]
  omega

lemma odd_power_mod (r : ℕ) : 2^(2*r+1)%2=0 := by
  rw [pow_succ]
  omega

lemma even_endpoint_affine : EventualAffine (fun r ↦ a (2^(2*r)-1)) 0 := by
  refine ⟨2/3,0,by norm_num,1,?_⟩
  intro r hr
  change (a (2^(2*r)-1):ℚ) = _
  have he : 2*r = 2*(r-1)+2 := by omega
  rw [he, dyadic_endpoint_even]
  push_cast
  have hr' : r=(r-1)+1 := by omega
  conv_rhs => rw [hr', pow_succ]
  ring

lemma odd_endpoint_affine : EventualAffine (fun r ↦ a (2^(2*r+1)-1)) 0 := by
  refine ⟨1,0,by norm_num,0,?_⟩
  intro r hr
  change (a (2^(2*r+1)-1):ℚ) = _
  rw [dyadic_endpoint_odd]
  norm_num

/-- At each fixed positive offset, both dyadic parity classes eventually
have an affine expression in `3^r`. The integral constant has the parity
of the original term at that offset. -/
theorem dyadic_eventual_affine (k : ℕ) (hk : 0<k) :
    EventualAffine (fun r ↦ a (2^(2*r)+k)) (a k) ∧
    EventualAffine (fun r ↦ a (2^(2*r+1)+k)) (a k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk1 : k=1
    · subst k
      have hconst := EventualAffine.constant 1
      have hE := even_endpoint_affine.step hconst
      have hO := odd_endpoint_affine.step hconst
      constructor
      · apply (hE.parity (by norm_num [one])).congr 1
        intro r hr
        rw [even_shift_odd _ 1 (by positivity) (even_power_mod r hr) (by decide)]
        have hbase : a (2^(2*r)/2+1/2)=1 := by
          rw [even_power_half r hr]
          simpa [one] using even_pow (2*(r-1)+1) 1
        rw [hbase]
        congr 2
      · apply (hO.parity (by norm_num [one])).congr 0
        intro r hr
        rw [even_shift_odd _ 1 (by positivity) (odd_power_mod r) (by decide)]
        have hbase : a (2^(2*r+1)/2+1/2)=1 := by
          rw [odd_power_half]
          simpa [one] using even_pow (2*r) 1
        rw [hbase]
        congr 2
    · have hhalf := ih (k/2) (by omega) (by omega)
      by_cases he : k%2=0
      · have hval : a (k/2)=a k := by
          have heq : k=2*(k/2) := by omega
          rw [heq, even]
          congr 1
          omega
        constructor
        · apply ((hhalf.2.shift_down).parity (by rw [hval])).congr 1
          intro r hr
          rw [even_shift_even _ _ (even_power_mod r hr) he, even_power_half r hr]
        · apply (hhalf.1.parity (by rw [hval])).congr 0
          intro r hr
          rw [even_shift_even _ _ (odd_power_mod r) he, odd_power_half]
      · have hkodd : k%2=1 := by omega
        have hprev := ih (k-2) (by omega) (by omega)
        have hpar : ((a (k-2):ℤ)+a (k/2))%2=(a k:ℤ)%2 := by
          have hd := difference (k/2) (by omega)
          have hkm : 2*(k/2)-1=k-2 := by omega
          have hkp : 2*(k/2)+1=k := by omega
          rw [hkm,hkp] at hd
          rcases hd with hd | hd <;> omega
        constructor
        · apply ((hprev.1.step hhalf.2.shift_down).parity hpar).congr 1
          intro r hr
          rw [even_shift_odd _ _ (by positivity) (even_power_mod r hr) hkodd,
            even_power_half r hr]
          congr 2
          exact (Nat.add_sub_assoc (by omega) _).symm
        · apply ((hprev.2.step hhalf.1).parity hpar).congr 0
          intro r hr
          rw [even_shift_odd _ _ (by positivity) (odd_power_mod r) hkodd,
            odd_power_half]
          congr 2
          exact (Nat.add_sub_assoc (by omega) _).symm

#print axioms dyadic_eventual_affine

lemma affine_slope_nonneg {f : ℕ → ℕ} {q : ℚ} {b : ℤ} {R : ℕ}
    (hf : ∀ r, R≤r → (f r:ℚ)=q*3^r+b) : 0≤q := by
  by_contra hq
  have hn : 0 < -q := by linarith
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt ((b:ℚ)/(-q)) (show (1:ℚ)<3 by norm_num)
  let r := max R N
  have hp : (3:ℚ)^N ≤ 3^r := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := (div_lt_iff₀ hn).mp (lt_of_lt_of_le hN hp)
  have he := hf r (by omega)
  have hf0 : (0:ℚ) ≤ f r := Nat.cast_nonneg _
  nlinarith

lemma affine_grows {f : ℕ → ℕ} {q : ℚ} {b : ℤ} {R : ℕ}
    (hf : ∀ r, R≤r → (f r:ℚ)=q*3^r+b) (hq : 0<q) (M : ℕ) :
    ∃ S : ℕ, ∀ r, S≤r → M<f r := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (((M:ℚ)-b)/q) (show (1:ℚ)<3 by norm_num)
  refine ⟨max R N,?_⟩
  intro r hr
  have hp : (3:ℚ)^N ≤ 3^r := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht := (div_lt_iff₀ hq).mp (lt_of_lt_of_le hN hp)
  have he := hf r (by omega)
  exact_mod_cast (show (M:ℚ)<f r by nlinarith)

/-- A parity mismatch rules out zero slope, so the values grow beyond every bound. -/
lemma EventualAffine.grows_of_parity {f : ℕ → ℕ} {p : ℤ}
    (hf : EventualAffine f p) (T : ℕ)
    (hpar : ∀ r, T≤r → (f r:ℤ)%2 ≠ p%2) (M : ℕ) :
    ∃ S : ℕ, ∀ r, S≤r → M<f r := by
  obtain ⟨q,b,hb,R,hf⟩ := hf
  have hq := affine_slope_nonneg hf
  have hq0 : q≠0 := by
    intro heq
    have he := hf (max R T) (by omega)
    simp only [heq, zero_mul, zero_add] at he
    have hi : (f (max R T):ℤ)=b := by exact_mod_cast he
    have hh := hpar (max R T) (by omega)
    rw [hi,hb] at hh
    exact hh rfl
  exact affine_grows hf (lt_of_le_of_ne hq (Ne.symm hq0)) M

lemma pow_even_mod_three (r : ℕ) : 2^(2*r)%3=1 := by
  have he : 2^(2*r) = 4^r := by rw [pow_mul]; norm_num
  rw [he, Nat.pow_mod]
  norm_num

lemma pow_odd_mod_three (r : ℕ) : 2^(2*r+1)%3=2 := by
  rw [pow_succ, Nat.mul_mod, pow_even_mod_three]

theorem dyadic_even_offset_grows (k : ℕ) (hk : 0<k) (hk3 : k%3≠1) (M : ℕ) :
    ∃ S : ℕ, ∀ r, S≤r → M<a (2^(2*r)+k) := by
  apply (dyadic_eventual_affine k hk).1.grows_of_parity 0 _ M
  intro r hr
  have hp := parity k hk
  have hq := parity (2^(2*r)+k) (by positivity)
  have hm : (2^(2*r)+k)%3 = (1+k%3)%3 := by
    rw [Nat.add_mod, pow_even_mod_three]
  rw [hm] at hq
  have hlt : k%3<3 := Nat.mod_lt _ (by omega)
  interval_cases h3 : k%3 <;> simp_all <;> omega

theorem dyadic_odd_offset_grows (k : ℕ) (hk : 0<k) (hk3 : k%3≠2) (M : ℕ) :
    ∃ S : ℕ, ∀ r, S≤r → M<a (2^(2*r+1)+k) := by
  apply (dyadic_eventual_affine k hk).2.grows_of_parity 0 _ M
  intro r hr
  have hp := parity k hk
  have hq := parity (2^(2*r+1)+k) (by positivity)
  have hm : (2^(2*r+1)+k)%3 = (2+k%3)%3 := by
    rw [Nat.add_mod, pow_odd_mod_three]
  rw [hm] at hq
  have hlt : k%3<3 := Nat.mod_lt _ (by omega)
  interval_cases h3 : k%3 <;> simp_all <;> omega

#print axioms dyadic_even_offset_grows
#print axioms dyadic_odd_offset_grows

theorem dyadic_even_avoids_even (k : ℕ) (hk : 0<k) (M : ℕ) (hM : M%2=0) :
    ∃ S : ℕ, ∀ r, S≤r → a (2^(2*r)+k) ≠ M := by
  by_cases hk3 : k%3=1
  · refine ⟨0,?_⟩
    intro r hr heq
    have hp := parity (2^(2*r)+k) (by positivity)
    have hn : (2^(2*r)+k)%3 ≠ 0 := by
      rw [Nat.add_mod,pow_even_mod_three,hk3]
      norm_num
    rw [if_neg hn,heq,hM] at hp
    omega
  · obtain ⟨S,hS⟩ := dyadic_even_offset_grows k hk hk3 M
    exact ⟨S,fun r hr ↦ (ne_of_gt (hS r hr))⟩

theorem dyadic_odd_avoids_even (k : ℕ) (hk : 0<k) (M : ℕ) (hM : M%2=0) :
    ∃ S : ℕ, ∀ r, S≤r → a (2^(2*r+1)+k) ≠ M := by
  by_cases hk3 : k%3=2
  · refine ⟨0,?_⟩
    intro r hr heq
    have hp := parity (2^(2*r+1)+k) (by positivity)
    have hn : (2^(2*r+1)+k)%3 ≠ 0 := by
      rw [Nat.add_mod,pow_odd_mod_three,hk3]
      norm_num
    rw [if_neg hn,heq,hM] at hp
    omega
  · obtain ⟨S,hS⟩ := dyadic_odd_offset_grows k hk hk3 M
    exact ⟨S,fun r hr ↦ (ne_of_gt (hS r hr))⟩

/-- Any fixed even target eventually disappears from any fixed offset after
a power of two. This is a limitation of the fixed-offset search method,
not a counterexample to surjectivity. -/
theorem fixed_offset_avoids_even (k M : ℕ) (hM : M%2=0) :
    ∃ S : ℕ, ∀ m, S ≤ m → a (2^m+k) ≠ M := by
  by_cases hk : k=0
  · subst k
    refine ⟨0,?_⟩
    intro m hm heq
    have hv : a (2^m)=1 := by simpa [one] using even_pow m 1
    simp only [Nat.add_zero,hv] at heq
    omega
  · obtain ⟨R,hR⟩ := dyadic_even_avoids_even k (by omega) M hM
    obtain ⟨S,hS⟩ := dyadic_odd_avoids_even k (by omega) M hM
    refine ⟨2*max R S,?_⟩
    intro m hm
    by_cases he : m%2=0
    · have h := hR (m/2) (by omega)
      have hi : 2*(m/2)=m := by omega
      rwa [hi] at h
    · have h := hS (m/2) (by omega)
      have hi : 2*(m/2)+1=m := by omega
      rwa [hi] at h

/-- Increasing the dyadic exponent alone cannot find a fixed even value
indefinitely in a window whose width stays bounded. -/
theorem fixed_window_avoids_even (K M : ℕ) (hM : M%2=0) :
    ∃ S : ℕ, ∀ m, S ≤ m → ∀ k, k≤K → a (2^m+k) ≠ M := by
  induction K with
  | zero =>
    obtain ⟨S,hS⟩ := fixed_offset_avoids_even 0 M hM
    refine ⟨S,?_⟩
    intro m hm k hk
    have hk0 : k=0 := by omega
    subst k
    exact hS m hm
  | succ K ih =>
    obtain ⟨R,hR⟩ := ih
    obtain ⟨S,hS⟩ := fixed_offset_avoids_even (K+1) M hM
    refine ⟨max R S,?_⟩
    intro m hm k hk
    by_cases he : k=K+1
    · subst k
      exact hS m (by omega)
    · exact hR m (by omega) k (by omega)

#print axioms fixed_offset_avoids_even
#print axioms fixed_window_avoids_even

lemma EventualAffine.recurrence {f : ℕ → ℕ} {p : ℤ} (h : EventualAffine f p) :
    ∃ R : ℕ, ∀ r, R≤r → f (r+2)+3*f r=4*f (r+1) := by
  obtain ⟨q,b,hb,R,hf⟩ := h
  refine ⟨R,?_⟩
  intro r hr
  have h0 := hf r hr
  have h1 := hf (r+1) (by omega)
  have h2 := hf (r+2) (by omega)
  have he : (f (r+2):ℚ)+3*f r=4*f (r+1) := by
    rw [h0,h1,h2]
    rw [show r+2=(r+1)+1 by omega]
    simp only [pow_succ]
    ring
  exact_mod_cast he

/-- The affine statement has an integer-only recurrence formulation.
The threshold depends on the offset. -/
theorem fixed_offset_eventual_recurrence (k : ℕ) (hk : 0<k) :
    ∃ S : ℕ, ∀ m, S ≤ m →
      a (2^(m+4)+k)+3*a (2^m+k)=4*a (2^(m+2)+k) := by
  obtain ⟨R,hR⟩ := (dyadic_eventual_affine k hk).1.recurrence
  obtain ⟨S,hS⟩ := (dyadic_eventual_affine k hk).2.recurrence
  refine ⟨2*max R S,?_⟩
  intro m hm
  by_cases he : m%2=0
  · have h := hR (m/2) (by omega)
    have h0 : 2*(m/2)=m := by omega
    have h1 : 2*(m/2+1)=m+2 := by omega
    have h2 : 2*(m/2+2)=m+4 := by omega
    simpa only [h0,h1,h2] using h
  · have h := hS (m/2) (by omega)
    have h0 : 2*(m/2)+1=m := by omega
    have h1 : 2*(m/2+1)+1=m+2 := by omega
    have h2 : 2*(m/2+2)+1=m+4 := by omega
    simpa only [h0,h1,h2] using h

#print axioms fixed_offset_eventual_recurrence
end A109671Research
