import SeedGraph

/-! Generated finite certificates, independently checked by the Lean kernel.
This establishes only the listed finite exponents, not H2 for all exponents. -/
namespace A109671Research
open OeisA109671
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem certified_type_0 : BoundaryType 3 1 1 := by
  exact boundaryType_three

theorem certified_type_1 : BoundaryType 5 1 1 := by
  exact boundaryType_step (j := 8) (k := 220) certified_type_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_2 : BoundaryType 3 5 1 := by
  exact boundaryType_step (j := 11) (k := 1916) certified_type_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_3 : BoundaryType 5 7 1 := by
  exact boundaryType_step (j := 11) (k := 1772) certified_type_2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_4 : BoundaryType 11 13 2 := by
  exact boundaryType_step (j := 13) (k := 5936) certified_type_1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_5 : BoundaryType 23 25 2 := by
  exact boundaryType_step (j := 15) (k := 5600) certified_type_3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_6 : BoundaryType 5 3 1 := by
  exact boundaryType_step (j := 10) (k := 556) certified_type_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_7 : BoundaryType 9 11 2 := by
  exact boundaryType_step (j := 14) (k := 9160) certified_type_6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_8 : BoundaryType 3 43 1 := by
  exact boundaryType_step (j := 13) (k := 7804) certified_type_7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_9 : BoundaryType 3 17 1 := by
  exact boundaryType_step (j := 18) (k := 15676) certified_type_3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_10 : BoundaryType 13 19 2 := by
  exact boundaryType_step (j := 16) (k := 14176) certified_type_9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_11 : BoundaryType 7 1 1 := by
  exact boundaryType_step (j := 15) (k := 6068) certified_type_0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_12 : BoundaryType 5 49 1 := by
  exact boundaryType_step (j := 17) (k := 23996) certified_type_11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_13 : BoundaryType 9 19 2 := by
  exact boundaryType_step (j := 15) (k := 23240) certified_type_9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_14 : BoundaryType 5 11 1 := by
  exact boundaryType_step (j := 15) (k := 11804) certified_type_3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_15 : BoundaryType 7 15 1 := by
  exact boundaryType_step (j := 16) (k := 12436) certified_type_14
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_16 : BoundaryType 7 33 1 := by
  exact boundaryType_step (j := 16) (k := 39292) certified_type_15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_17 : BoundaryType 5 59 1 := by
  exact boundaryType_step (j := 13) (k := 5372) certified_type_16
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_18 : BoundaryType 13 11 2 := by
  exact boundaryType_step (j := 20) (k := 51640) certified_type_17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_19 : BoundaryType 7 11 1 := by
  exact boundaryType_step (j := 13) (k := 7892) certified_type_2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_type_20 : BoundaryType 17 19 2 := by
  exact boundaryType_step (j := 14) (k := 11248) certified_type_19
    (by decide) (by decide) (by decide) (by decide) (by decide) (by unfold EdgeChecks; decide +kernel)

theorem certified_power_0 : ∃ n : ℕ, 0<n ∧ a n=2^0 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 1 0 (by decide)
  have hc : (boundaryListRow 3 1 (1+1) 0).getD 0 0=2^0 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_0

theorem certified_power_1 : ∃ n : ℕ, 0<n ∧ a n=2^1 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 5 17 (by decide)
  have hc : (boundaryListRow 3 1 (5+1) 17).getD 17 0=2^1 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_1

theorem certified_power_2 : ∃ n : ℕ, 0<n ∧ a n=2^2 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 3 5 (by decide)
  have hc : (boundaryListRow 3 1 (3+1) 5).getD 5 0=2^2 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_2

theorem certified_power_3 : ∃ n : ℕ, 0<n ∧ a n=2^3 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 2 1 (by decide)
  have hc : (boundaryListRow 3 1 (2+1) 1).getD 1 0=2^3 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_3

theorem certified_power_4 : ∃ n : ℕ, 0<n ∧ a n=2^4 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 8 61 (by decide)
  have hc : (boundaryListRow 3 1 (8+1) 61).getD 61 0=2^4 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_4

theorem certified_power_5 : ∃ n : ℕ, 0<n ∧ a n=2^5 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 10 37 (by decide)
  have hc : (boundaryListRow 3 1 (10+1) 37).getD 37 0=2^5 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_5

theorem certified_power_6 : ∃ n : ℕ, 0<n ∧ a n=2^6 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 12 277 (by decide)
  have hc : (boundaryListRow 3 1 (12+1) 277).getD 277 0=2^6 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_6

theorem certified_power_7 : ∃ n : ℕ, 0<n ∧ a n=2^7 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 9 53 (by decide)
  have hc : (boundaryListRow 5 1 (9+1) 53).getD 53 0=2^7 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_7

theorem certified_power_8 : ∃ n : ℕ, 0<n ∧ a n=2^8 := by
  obtain ⟨n,hn,ha⟩ := certified_type_0.attains 14 85 (by decide)
  have hc : (boundaryListRow 3 1 (14+1) 85).getD 85 0=2^8 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_8

theorem certified_power_9 : ∃ n : ℕ, 0<n ∧ a n=2^9 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 16 277 (by decide)
  have hc : (boundaryListRow 5 1 (16+1) 277).getD 277 0=2^9 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_9

theorem certified_power_10 : ∃ n : ℕ, 0<n ∧ a n=2^10 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 15 245 (by decide)
  have hc : (boundaryListRow 5 1 (15+1) 245).getD 245 0=2^10 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_10

theorem certified_power_11 : ∃ n : ℕ, 0<n ∧ a n=2^11 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 26 2635 (by decide)
  have hc : (boundaryListRow 5 1 (26+1) 2635).getD 2635 0=2^11 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_11

theorem certified_power_12 : ∃ n : ℕ, 0<n ∧ a n=2^12 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 22 4459 (by decide)
  have hc : (boundaryListRow 5 1 (22+1) 4459).getD 4459 0=2^12 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_12

theorem certified_power_13 : ∃ n : ℕ, 0<n ∧ a n=2^13 := by
  obtain ⟨n,hn,ha⟩ := certified_type_3.attains 28 4285 (by decide)
  have hc : (boundaryListRow 5 7 (28+1) 4285).getD 4285 0=2^13 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_13

theorem certified_power_14 : ∃ n : ℕ, 0<n ∧ a n=2^14 := by
  obtain ⟨n,hn,ha⟩ := certified_type_5.attains 21 4735 (by decide)
  have hc : (boundaryListRow 23 25 (21+2) 4735).getD 4735 0=2^14 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_14

theorem certified_power_15 : ∃ n : ℕ, 0<n ∧ a n=2^15 := by
  obtain ⟨n,hn,ha⟩ := certified_type_4.attains 20 2087 (by decide)
  have hc : (boundaryListRow 11 13 (20+2) 2087).getD 2087 0=2^15 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_15

theorem certified_power_16 : ∃ n : ℕ, 0<n ∧ a n=2^16 := by
  obtain ⟨n,hn,ha⟩ := certified_type_8.attains 28 4801 (by decide)
  have hc : (boundaryListRow 3 43 (28+1) 4801).getD 4801 0=2^16 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_16

theorem certified_power_17 : ∃ n : ℕ, 0<n ∧ a n=2^17 := by
  obtain ⟨n,hn,ha⟩ := certified_type_1.attains 30 14749 (by decide)
  have hc : (boundaryListRow 5 1 (30+1) 14749).getD 14749 0=2^17 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_17

theorem certified_power_18 : ∃ n : ℕ, 0<n ∧ a n=2^18 := by
  obtain ⟨n,hn,ha⟩ := certified_type_13.attains 33 33025 (by decide)
  have hc : (boundaryListRow 9 19 (33+2) 33025).getD 33025 0=2^18 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_18

theorem certified_power_19 : ∃ n : ℕ, 0<n ∧ a n=2^19 := by
  obtain ⟨n,hn,ha⟩ := certified_type_10.attains 33 31921 (by decide)
  have hc : (boundaryListRow 13 19 (33+2) 31921).getD 31921 0=2^19 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_19

theorem certified_power_20 : ∃ n : ℕ, 0<n ∧ a n=2^20 := by
  obtain ⟨n,hn,ha⟩ := certified_type_12.attains 35 46877 (by decide)
  have hc : (boundaryListRow 5 49 (35+1) 46877).getD 46877 0=2^20 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_20

theorem certified_power_21 : ∃ n : ℕ, 0<n ∧ a n=2^21 := by
  obtain ⟨n,hn,ha⟩ := certified_type_18.attains 30 10085 (by decide)
  have hc : (boundaryListRow 13 11 (30+2) 10085).getD 10085 0=2^21 := by decide +kernel
  exact ⟨n,hn,ha.trans hc⟩
#print axioms certified_power_21

theorem powers_two_through_21 (e : ℕ) (he : e≤21) :
    ∃ n : ℕ, 0<n ∧ a n=2^e := by
  interval_cases e
  · exact certified_power_0
  · exact certified_power_1
  · exact certified_power_2
  · exact certified_power_3
  · exact certified_power_4
  · exact certified_power_5
  · exact certified_power_6
  · exact certified_power_7
  · exact certified_power_8
  · exact certified_power_9
  · exact certified_power_10
  · exact certified_power_11
  · exact certified_power_12
  · exact certified_power_13
  · exact certified_power_14
  · exact certified_power_15
  · exact certified_power_16
  · exact certified_power_17
  · exact certified_power_18
  · exact certified_power_19
  · exact certified_power_20
  · exact certified_power_21
#print axioms powers_two_through_21
end A109671Research
