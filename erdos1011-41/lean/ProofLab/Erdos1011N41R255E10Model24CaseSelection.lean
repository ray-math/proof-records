import ProofLab.Erdos1011N41StructuredException
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks0
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks1
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks2
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks3
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks4
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks5
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks6
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks7
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks8
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks9
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks10
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks11
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks12
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks13
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks14
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks15
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks16
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks17
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks18
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks19
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks20
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks21
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks22
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks23
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks24
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks25
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks26
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks27
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks28
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks29
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks30
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks31
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks32
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks33
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks34
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks35
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks36
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks37
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks38
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks39
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks40
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks41
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks42
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks43
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks44
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks45
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks46
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks47
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks48
import ProofLab.Erdos1011N41R255E10Model24FamilyLinks49
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R255E10Model24_case_selection
    {A B P : Finset Nat}
    (hA : ∀ I ∈ A, I ∈ erdos1011N41R255E10Model24U)
    (hB : ∀ I ∈ B, I ∈ erdos1011N41R255E10Model24U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hcaps : (A.card ≤ 14 ∧ B.card ≤ 15) ∨ (A.card ≤ 15 ∧ B.card ≤ 14))
    (hsur : (62 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 63)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 255) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage 10 A) (hcovB : Erdos1011Coverage 10 B)
    (hrainA : ∀ fam ∈ erdos1011N41R255E10Model24Fams, ∃ j, j < erdos1011N41R255E10Model24U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model24U[j]! ∈ A)
    (hrainB : ∀ fam ∈ erdos1011N41R255E10Model24Fams, ∃ j, j < erdos1011N41R255E10Model24U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model24U[j]! ∈ B)
    (hcovS : ∀ v < 10, (255 : Nat).testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& 255) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& 255) = 0 ∧ I &&& K ≠ 0) : False := by
  have hU : erdos1011N41R255E10Model24U.Nodup := by decide +kernel
  have hOut : ∀ I ∈ erdos1011N41R255E10Model24U, (I.testBit 8 = true ∨ I.testBit 9 = true) → I ^^^ (I &&& 255) ≠ 0 := by decide +kernel
  have hCand : ∀ I ∈ erdos1011N41R255E10Model24U, I.testBit 8 = true → I.testBit 9 = true → I ∈ ([768, 769, 770, 772, 773, 776, 778, 784, 786, 788, 800, 801, 804, 805, 808, 832, 833, 836, 837, 840, 864, 865, 868, 869, 872, 896, 897, 898, 900, 901, 904, 906, 912, 914, 916, 928, 929, 932, 933, 936, 960, 961, 964, 965, 968, 992, 993, 996, 997, 1000] : List Nat) := by decide +kernel
  have hbitCheck : (List.range erdos1011N41R255E10Model24U.length).all (fun j =>
    decide (erdos1011N41R255E10Model24U[j]! ^^^ (erdos1011N41R255E10Model24U[j]! &&& 255) = 0 → 
      (structuredSubSMask erdos1011N41R255E10Model24U 255).testBit j = true)) = true := by decide +kernel
  have hbit : ∀ j (hj : j < erdos1011N41R255E10Model24U.length), erdos1011N41R255E10Model24U[j] ^^^ (erdos1011N41R255E10Model24U[j] &&& 255) = 0 →
    (structuredSubSMask erdos1011N41R255E10Model24U 255).testBit j = true := by
    intro j hj hs
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheck j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R255E10Model24U j hj]; exact hs)
  obtain ⟨F,hF,hFlist,hFpos⟩ := structured_choose_two_outside_exception (t := 62) (u := 8) (v := 9) (by decide) (by decide) hB hPA hDC hsur (by change erdos1011Weight P ≤ 63; exact hW) hdom hNon hcovB hOut hCand
  have hf : ∀ a b, A.card ≤ a → B.card ≤ b → StructuredZeroExcessHyp 10 erdos1011N41R255E10Model24U erdos1011N41R255E10Model24Fams 62 255 63 [F] [1] a b A B P := by
    intro a b ha hb
    exact structured_one_case hU hA hB hPA hDC ha hb hsur (by omega) hdom hF hFpos hNon hcovA hcovB hrainA hrainB hcovS hmin hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFlist
  rcases hFlist with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> subst F
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case0_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case1_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case2_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case3_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case4_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case5_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case6_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case7_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case8_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case9_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case10_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case11_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case12_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case13_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case14_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case15_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case16_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case17_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case18_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case19_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case20_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case21_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case22_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case23_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case24_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case25_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case26_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case27_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case28_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case29_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case30_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case31_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case32_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case33_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case34_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case35_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case36_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case37_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case38_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case39_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case40_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case41_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case42_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case43_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case44_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case45_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case46_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case47_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case48_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case49_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case50_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case51_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case52_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case53_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case54_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case55_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case56_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case57_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case58_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case59_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case60_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case61_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case62_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case63_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case64_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case65_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case66_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case67_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case68_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case69_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case70_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case71_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case72_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case73_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case74_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case75_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case76_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case77_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case78_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case79_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case80_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case81_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case82_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case83_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case84_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case85_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case86_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case87_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case88_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case89_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case90_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case91_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case92_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case93_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case94_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case95_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case96_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case97_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M24_case98_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M24_case99_family_infeasible A B P
      rw [← erdos1011N41R255E10Model24_U_eq]
      exact hf 15 14 ha hb
#print axioms R255E10Model24_case_selection
end ProofLab.Erdos1011N41
