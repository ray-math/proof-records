import ProofLab.Erdos1011N41StructuredException
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks0
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks1
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks2
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks3
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks4
import ProofLab.Erdos1011N41R509E15Model24FamilyLinks5
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R509E15Model24_case_selection
    {A B P : Finset Nat}
    (hA : ∀ I ∈ A, I ∈ erdos1011N41R509E15Model24U)
    (hB : ∀ I ∈ B, I ∈ erdos1011N41R509E15Model24U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hcaps : (A.card ≤ 14 ∧ B.card ≤ 15) ∨ (A.card ≤ 15 ∧ B.card ≤ 14))
    (hsur : (57 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 58)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 509) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage 10 A) (hcovB : Erdos1011Coverage 10 B)
    (hrainA : ∀ fam ∈ erdos1011N41R509E15Model24Fams, ∃ j, j < erdos1011N41R509E15Model24U.length ∧ fam.testBit j = true ∧ erdos1011N41R509E15Model24U[j]! ∈ A)
    (hrainB : ∀ fam ∈ erdos1011N41R509E15Model24Fams, ∃ j, j < erdos1011N41R509E15Model24U.length ∧ fam.testBit j = true ∧ erdos1011N41R509E15Model24U[j]! ∈ B)
    (hcovS : ∀ v < 10, (509 : Nat).testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& 509) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& 509) = 0 ∧ I &&& K ≠ 0) : False := by
  have hU : erdos1011N41R509E15Model24U.Nodup := by decide +kernel
  have hOut : ∀ I ∈ erdos1011N41R509E15Model24U, (I.testBit 1 = true ∨ I.testBit 9 = true) → I ^^^ (I &&& 509) ≠ 0 := by decide +kernel
  have hCand : ∀ I ∈ erdos1011N41R509E15Model24U, I.testBit 1 = true → I.testBit 9 = true → I ∈ ([514, 522, 530, 770, 778, 786] : List Nat) := by decide +kernel
  have hbitCheck : (List.range erdos1011N41R509E15Model24U.length).all (fun j =>
    decide (erdos1011N41R509E15Model24U[j]! ^^^ (erdos1011N41R509E15Model24U[j]! &&& 509) = 0 → 
      (structuredSubSMask erdos1011N41R509E15Model24U 509).testBit j = true)) = true := by decide +kernel
  have hbit : ∀ j (hj : j < erdos1011N41R509E15Model24U.length), erdos1011N41R509E15Model24U[j] ^^^ (erdos1011N41R509E15Model24U[j] &&& 509) = 0 →
    (structuredSubSMask erdos1011N41R509E15Model24U 509).testBit j = true := by
    intro j hj hs
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheck j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R509E15Model24U j hj]; exact hs)
  obtain ⟨F,hF,hFlist,hFpos⟩ := structured_choose_two_outside_exception (t := 57) (u := 1) (v := 9) (by decide) (by decide) hB hPA hDC hsur (by change erdos1011Weight P ≤ 58; exact hW) hdom hNon hcovB hOut hCand
  have hf : ∀ a b, A.card ≤ a → B.card ≤ b → StructuredZeroExcessHyp 10 erdos1011N41R509E15Model24U erdos1011N41R509E15Model24Fams 57 509 58 [F] [1] a b A B P := by
    intro a b ha hb
    exact structured_one_case hU hA hB hPA hDC ha hb hsur (by omega) hdom hF hFpos hNon hcovA hcovB hrainA hrainB hcovS hmin hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFlist
  rcases hFlist with he | he | he | he | he | he <;> subst F
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case0_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case1_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case2_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case3_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case4_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case5_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case6_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case7_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case8_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case9_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R509E15M24_case10_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R509E15M24_case11_family_infeasible A B P
      rw [← erdos1011N41R509E15Model24_U_eq]
      exact hf 15 14 ha hb
#print axioms R509E15Model24_case_selection
end ProofLab.Erdos1011N41
