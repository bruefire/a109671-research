import Framework

/-! A precise size-control bridge. The existence of representatives satisfying
its size bound is not proved; the criterion is not a proof of surjectivity. -/
namespace A109671RetryAudit
open OeisA109671 A109671Research

lemma exact_of_small_modular_representative (M q n : ℕ)
    (hM : 0 < M) (hMq : M < q) (hindex : n < 2*q)
    (hmod : a n ≡ M [MOD q]) : a n=M := by
  have hb := linear_bound n
  have hvalue : a n ≤ q := by omega
  have hnot : a n ≠ q := by
    intro heq
    have hh : a n % q = M % q := hmod
    rw [heq,Nat.mod_self,Nat.mod_eq_of_lt hMq] at hh
    omega
  have hvalue' : a n < q := by omega
  have hh : a n % q = M % q := hmod
  rwa [Nat.mod_eq_of_lt hvalue',Nat.mod_eq_of_lt hMq] at hh

/-- A target-specific hitting-time condition suffices. It is an unproved
condition on this sequence, not a consequence of unrestricted modular coverage. -/
theorem surjective_of_small_modular_representatives
    (h : ∀ M : ℕ, 0 < M → ∃ e n : ℕ,
      M < 2^e ∧ 0 < n ∧ n < 2*2^e ∧ a n ≡ M [MOD 2^e]) :
    ∀ M : ℕ, 0 < M → ∃ n : ℕ, 0 < n ∧ a n=M := by
  intro M hM
  obtain ⟨e,n,hMq,hn,hindex,hmod⟩ := h M hM
  exact ⟨n,hn,exact_of_small_modular_representative M (2^e) n hM hMq hindex hmod⟩

#print axioms exact_of_small_modular_representative
#print axioms surjective_of_small_modular_representatives

/-- The size-controlled statement is an equivalent reformulation, not a
known weaker hypothesis or a new solution. -/
theorem surjective_iff_small_modular_representatives :
    (∀ M : ℕ, 0 < M → ∃ n : ℕ, 0 < n ∧ a n=M) ↔
    (∀ M : ℕ, 0 < M → ∃ e n : ℕ,
      M < 2^e ∧ 0 < n ∧ n < 2*2^e ∧ a n ≡ M [MOD 2^e]) := by
  constructor
  · intro h M hM
    obtain ⟨n,hn,ha⟩ := h M hM
    have hp := Nat.lt_two_pow_self (n := M+n+1)
    refine ⟨M+n+1,n,by omega,hn,by omega,?_⟩
    rw [ha]
  · exact surjective_of_small_modular_representatives

#print axioms surjective_iff_small_modular_representatives
end A109671RetryAudit
