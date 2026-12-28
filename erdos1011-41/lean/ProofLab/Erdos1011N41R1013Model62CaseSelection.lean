import ProofLab.Erdos1011N41StructuredException
import ProofLab.Erdos1011N41R1013Model62FamilyLinks0
import ProofLab.Erdos1011N41R1013Model62FamilyLinks1
import ProofLab.Erdos1011N41R1013Model62FamilyLinks2
import ProofLab.Erdos1011N41R1013Model62FamilyLinks3
import ProofLab.Erdos1011N41R1013Model62FamilyLinks4
import ProofLab.Erdos1011N41R1013Model62FamilyLinks5
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R1013Model62_case_selection
    {A B P : Finset Nat}
    (hA : ∀ I ∈ A, I ∈ erdos1011N41R1013Model62U)
    (hB : ∀ I ∈ B, I ∈ erdos1011N41R1013Model62U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hcaps : (A.card ≤ 14 ∧ B.card ≤ 15) ∨ (A.card ≤ 15 ∧ B.card ≤ 14))
    (hsur : (52 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 53)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 1013) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage 10 A) (hcovB : Erdos1011Coverage 10 B)
    (hrainA : ∀ fam ∈ erdos1011N41R1013Model62Fams, ∃ j, j < erdos1011N41R1013Model62U.length ∧ fam.testBit j = true ∧ erdos1011N41R1013Model62U[j]! ∈ A)
    (hrainB : ∀ fam ∈ erdos1011N41R1013Model62Fams, ∃ j, j < erdos1011N41R1013Model62U.length ∧ fam.testBit j = true ∧ erdos1011N41R1013Model62U[j]! ∈ B)
    (hcovS : ∀ v < 10, (1013 : Nat).testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& 1013) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& 1013) = 0 ∧ I &&& K ≠ 0) : False := by
  have hU : erdos1011N41R1013Model62U.Nodup := by decide +kernel
  have hOut : ∀ I ∈ erdos1011N41R1013Model62U, (I.testBit 1 = true ∨ I.testBit 3 = true) → I ^^^ (I &&& 1013) ≠ 0 := by decide +kernel
  have hCand : ∀ I ∈ erdos1011N41R1013Model62U, I.testBit 1 = true → I.testBit 3 = true → I ∈ ([10, 42, 74, 522, 554, 586] : List Nat) := by decide +kernel
  have hbitCheck : (List.range erdos1011N41R1013Model62U.length).all (fun j =>
    decide (erdos1011N41R1013Model62U[j]! ^^^ (erdos1011N41R1013Model62U[j]! &&& 1013) = 0 → 
      (structuredSubSMask erdos1011N41R1013Model62U 1013).testBit j = true)) = true := by decide +kernel
  have hbit : ∀ j (hj : j < erdos1011N41R1013Model62U.length), erdos1011N41R1013Model62U[j] ^^^ (erdos1011N41R1013Model62U[j] &&& 1013) = 0 →
    (structuredSubSMask erdos1011N41R1013Model62U 1013).testBit j = true := by
    intro j hj hs
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheck j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R1013Model62U j hj]; exact hs)
  obtain ⟨F,hF,hFlist,hFpos⟩ := structured_choose_two_outside_exception (t := 52) (u := 1) (v := 3) (by decide) (by decide) hB hPA hDC hsur (by change erdos1011Weight P ≤ 53; exact hW) hdom hNon hcovB hOut hCand
  have hf : ∀ a b, A.card ≤ a → B.card ≤ b → StructuredZeroExcessHyp 10 erdos1011N41R1013Model62U erdos1011N41R1013Model62Fams 52 1013 53 [F] [1] a b A B P := by
    intro a b ha hb
    exact structured_one_case hU hA hB hPA hDC ha hb hsur (by omega) hdom hF hFpos hNon hcovA hcovB hrainA hrainB hcovS hmin hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFlist
  rcases hFlist with he | he | he | he | he | he <;> subst F
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case0_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case1_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case2_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case3_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case4_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case5_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case6_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case7_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case8_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case9_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R1013M62_case10_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R1013M62_case11_family_infeasible A B P
      rw [← erdos1011N41R1013Model62_U_eq]
      exact hf 15 14 ha hb
#print axioms R1013Model62_case_selection
end ProofLab.Erdos1011N41
