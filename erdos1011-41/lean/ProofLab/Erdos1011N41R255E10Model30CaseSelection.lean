import ProofLab.Erdos1011N41StructuredException
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks0
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks1
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks2
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks3
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks4
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks5
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks6
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks7
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks8
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks9
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks10
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks11
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks12
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks13
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks14
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks15
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks16
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks17
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks18
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks19
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks20
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks21
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks22
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks23
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks24
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks25
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks26
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks27
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks28
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks29
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks30
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks31
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks32
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks33
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks34
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks35
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks36
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks37
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks38
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks39
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks40
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks41
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks42
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks43
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks44
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks45
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks46
import ProofLab.Erdos1011N41R255E10Model30FamilyLinks47
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R255E10Model30_case_selection
    {A B P : Finset Nat}
    (hA : ∀ I ∈ A, I ∈ erdos1011N41R255E10Model30U)
    (hB : ∀ I ∈ B, I ∈ erdos1011N41R255E10Model30U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hcaps : (A.card ≤ 14 ∧ B.card ≤ 15) ∨ (A.card ≤ 15 ∧ B.card ≤ 14))
    (hsur : (62 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 63)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 255) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage 10 A) (hcovB : Erdos1011Coverage 10 B)
    (hrainA : ∀ fam ∈ erdos1011N41R255E10Model30Fams, ∃ j, j < erdos1011N41R255E10Model30U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model30U[j]! ∈ A)
    (hrainB : ∀ fam ∈ erdos1011N41R255E10Model30Fams, ∃ j, j < erdos1011N41R255E10Model30U.length ∧ fam.testBit j = true ∧ erdos1011N41R255E10Model30U[j]! ∈ B)
    (hcovS : ∀ v < 10, (255 : Nat).testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& 255) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& 255) = 0 ∧ I &&& K ≠ 0) : False := by
  have hU : erdos1011N41R255E10Model30U.Nodup := by decide +kernel
  have hOut : ∀ I ∈ erdos1011N41R255E10Model30U, (I.testBit 8 = true ∨ I.testBit 9 = true) → I ^^^ (I &&& 255) ≠ 0 := by decide +kernel
  have hCand : ∀ I ∈ erdos1011N41R255E10Model30U, I.testBit 8 = true → I.testBit 9 = true → I ∈ ([768, 769, 770, 772, 773, 776, 778, 784, 786, 788, 800, 801, 802, 804, 805, 816, 818, 820, 832, 833, 836, 837, 840, 864, 865, 868, 869, 896, 897, 898, 900, 901, 904, 906, 928, 929, 930, 932, 933, 960, 961, 964, 965, 968, 992, 993, 996, 997] : List Nat) := by decide +kernel
  have hbitCheck : (List.range erdos1011N41R255E10Model30U.length).all (fun j =>
    decide (erdos1011N41R255E10Model30U[j]! ^^^ (erdos1011N41R255E10Model30U[j]! &&& 255) = 0 → 
      (structuredSubSMask erdos1011N41R255E10Model30U 255).testBit j = true)) = true := by decide +kernel
  have hbit : ∀ j (hj : j < erdos1011N41R255E10Model30U.length), erdos1011N41R255E10Model30U[j] ^^^ (erdos1011N41R255E10Model30U[j] &&& 255) = 0 →
    (structuredSubSMask erdos1011N41R255E10Model30U 255).testBit j = true := by
    intro j hj hs
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheck j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R255E10Model30U j hj]; exact hs)
  obtain ⟨F,hF,hFlist,hFpos⟩ := structured_choose_two_outside_exception (t := 62) (u := 8) (v := 9) (by decide) (by decide) hB hPA hDC hsur (by change erdos1011Weight P ≤ 63; exact hW) hdom hNon hcovB hOut hCand
  have hf : ∀ a b, A.card ≤ a → B.card ≤ b → StructuredZeroExcessHyp 10 erdos1011N41R255E10Model30U erdos1011N41R255E10Model30Fams 62 255 63 [F] [1] a b A B P := by
    intro a b ha hb
    exact structured_one_case hU hA hB hPA hDC ha hb hsur (by omega) hdom hF hFpos hNon hcovA hcovB hrainA hrainB hcovS hmin hbit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hFlist
  rcases hFlist with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he <;> subst F
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case0_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case1_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case2_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case3_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case4_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case5_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case6_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case7_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case8_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case9_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case10_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case11_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case12_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case13_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case14_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case15_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case16_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case17_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case18_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case19_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case20_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case21_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case22_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case23_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case24_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case25_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case26_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case27_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case28_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case29_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case30_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case31_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case32_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case33_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case34_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case35_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case36_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case37_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case38_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case39_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case40_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case41_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case42_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case43_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case44_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case45_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case46_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case47_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case48_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case49_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case50_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case51_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case52_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case53_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case54_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case55_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case56_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case57_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case58_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case59_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case60_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case61_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case62_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case63_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case64_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case65_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case66_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case67_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case68_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case69_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case70_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case71_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case72_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case73_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case74_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case75_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case76_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case77_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case78_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case79_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case80_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case81_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case82_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case83_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case84_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case85_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case86_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case87_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case88_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case89_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case90_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case91_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case92_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case93_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
  · rcases hcaps with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · apply erdos1011N41R255E10M30_case94_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 14 15 ha hb
    · apply erdos1011N41R255E10M30_case95_family_infeasible A B P
      rw [← erdos1011N41R255E10Model30_U_eq]
      exact hf 15 14 ha hb
#print axioms R255E10Model30_case_selection
end ProofLab.Erdos1011N41
