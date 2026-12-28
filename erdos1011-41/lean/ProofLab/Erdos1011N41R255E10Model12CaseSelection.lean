import ProofLab.Erdos1011N41StructuredException
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks0
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks1
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks2
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks3
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks4
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks5
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks6
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks7
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks8
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks9
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks10
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks11
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks12
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks13
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks14
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks15
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks16
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks17
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks18
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks19
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks20
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks21
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks22
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks23
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks24
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks25
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks26
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks27
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks28
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks29
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks30
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks31
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks32
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks33
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks34
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks35
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks36
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks37
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks38
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks39
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks40
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks41
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks42
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks43
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks44
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks45
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks46
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks47
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks48
import ProofLab.Erdos1011N41R255E10Model12FamilyLinks49
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R255E10Model12_case_selection
    {A B P : Finset Nat}
    (hA : ∀ I ∈ A, I ∈ erdos1011N41R255E10Model12U)
    (hB : ∀ I ∈ B, I ∈ erdos1011N41R255E10Model12U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hcaps : (A.card ≤ 14 ∧ B.card ≤ 15) ∨ (A.card ≤ 15 ∧ B.card ≤ 14))
    (hsur : (62 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 63)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 255) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage 10 A) (hcovB : Erdos1011Coverage 10 B)
    (hrainA : ∀ fam ∈ erdos1011N41R255E10Model12Fams, ∃ j, j < erdos1011N41R255E10Model12U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model12U[j]! ∈ A)
    (hrainB : ∀ fam ∈ erdos1011N41R255E10Model12Fams, ∃ j, j < erdos1011N41R255E10Model12U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model12U[j]! ∈ B)
    (hcovS : ∀ v < 10, (255 : Nat).testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& 255) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& 255) = 0 ∧ I &&& K ≠ 0) : False := by
  have hU : erdos1011N41R255E10Model12U.Nodup := by decide +kernel
  have hOut : ∀ I ∈ erdos1011N41R255E10Model12U, (I.testBit 8 = true ∨ I.testBit 9 = true) → I ^^^ (I &&& 255) ≠ 0 := by decide +kernel
  have hCand : ∀ I ∈ erdos1011N41R255E10Model12U, I.testBit 8 = true → I.testBit 9 = true → I ∈ ([768, 769, 770, 772, 773, 776, 778, 784, 786, 788, 800, 801, 802, 804, 805, 808, 810, 832, 833, 834, 836, 837, 848, 850, 852, 864, 865, 866, 868, 869, 896, 897, 900, 901, 912, 916, 928, 929, 932, 933, 960, 961, 964, 965, 976, 980, 992, 993, 996, 997] : List Nat) := by decide +kernel
  have hbitCheck : (List.range erdos1011N41R255E10Model12U.length).all (fun j =>
    decide (erdos1011N41R255E10Model12U[j]! ^^^ (erdos1011N41R255E10Model12U[j]! &&& 255) = 0 → 
      (structuredSubSMask erdos1011N41R255E10Model12U 255).testBit j = true)) = true := by decide +kernel
  have hbit : ∀ j (hj : j < erdos1011N41R255E10Model12U.length), erdos1011N41R255E10Model12U[j] ^^^ (erdos1011N41R255E10Model12U[j] &&& 255) = 0 →
    (structuredSubSMask erdos1011N41R255E10Model12U 255).testBit j = true := by
    intro j hj hs
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheck j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R255E10Model12U j hj]; exact hs)
  obtain ⟨F,hF,hFlist,hFpos⟩ := structured_choose_two_outside_exception (t := 62) (u := 8) (v := 9) (by decide) (by decide) hB hPA hDC hsur (by change erdos1011Weight P ≤ 63; exact hW) hdom hNon hcovB hOut hCand
  have hf : ∀ a b, A.card ≤ a → B.card ≤ b → StructuredZeroExcessHyp 10 erdos1011N41R255E10Model12U erdos1011N41R255E10Model12Fams 62 255 63 [F] [1] a b A B P := by
    intro a b ha hb
    exact structured_one_case hU hA hB hPA hDC ha hb hsur (by omega) hdom hF hFpos hNon hcovA hcovB hrainA hrainB hcovS hmin hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFlist
  rcases hFlist with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> subst F
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case0_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case1_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case2_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case3_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case4_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case5_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case6_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case7_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case8_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case9_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case10_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case11_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case12_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case13_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case14_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case15_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case16_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case17_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case18_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case19_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case20_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case21_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case22_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case23_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case24_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case25_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case26_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case27_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case28_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case29_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case30_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case31_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case32_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case33_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case34_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case35_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case36_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case37_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case38_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case39_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case40_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case41_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case42_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case43_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case44_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case45_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case46_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case47_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case48_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case49_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case50_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case51_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case52_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case53_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case54_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case55_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case56_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case57_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case58_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case59_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case60_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case61_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case62_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case63_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case64_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case65_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case66_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case67_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case68_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case69_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case70_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case71_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case72_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case73_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case74_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case75_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case76_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case77_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case78_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case79_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case80_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case81_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case82_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case83_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case84_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case85_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case86_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case87_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case88_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case89_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case90_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case91_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case92_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case93_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case94_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case95_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case96_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case97_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M12_case98_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M12_case99_family_infeasible A B P
      rw [← erdos1011N41R255E10Model12_U_eq]
      exact hf 15 14 ha hb
#print axioms R255E10Model12_case_selection
end ProofLab.Erdos1011N41
