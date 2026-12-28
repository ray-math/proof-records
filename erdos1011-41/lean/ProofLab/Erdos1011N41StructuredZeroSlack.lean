import ProofLab.Erdos1011N41StructuredOneCase
namespace ProofLab.Erdos1011N41

theorem structured_slack_zero {A B P : Finset Nat} {t : Int}
    (hp : P ⊆ A) (hd : Erdos1011DegreeCompatible A B)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hsur : t ≤ erdos1011Surplus A B)
    (hw : erdos1011Weight P ≤ t) :
    erdos1011Weight P = t ∧ erdos1011Slack P B = 0 ∧ erdos1011Surplus A B = t ∧
    (∀ K ∈ B, structuredExcess P K = 0) ∧
    (∀ I ∈ A, I ∉ P → erdos1011CrossCount B I = erdos1011Weight16 I) := by
  classical
  have hnon : ∀ K ∈ B, 0 ≤ structuredExcess P K := by
    intro K hK
    unfold structuredExcess
    have h := Int.ofNat_le.mpr (hdom K hK)
    omega
  have hsl : erdos1011Slack P B = ∑ K ∈ B, structuredExcess P K := rfl
  have hslnon : 0 ≤ erdos1011Slack P B := by rw [hsl]; exact Finset.sum_nonneg hnon
  have hupper := erdos1011_surplus_le_weight_sub_slack A B P hp hd.1
  have hW_eq : erdos1011Weight P = t := by omega
  have hsl_eq : erdos1011Slack P B = 0 := by omega
  have hsur_eq : erdos1011Surplus A B = t := by omega
  have hothers : ∀ K ∈ B, structuredExcess P K = 0 := by
    intro K hK
    have hk := hnon K hK
    have hc := Finset.sum_erase_add B (structuredExcess P) hK
    have hnon' : 0 ≤ ∑ L ∈ B.erase K, structuredExcess P L := Finset.sum_nonneg (fun L hL => hnon L (Finset.mem_of_mem_erase hL))
    rw [← hsl,hsl_eq] at hc
    omega
  refine ⟨hW_eq,hsl_eq,hsur_eq,hothers,?_⟩
  intro I hI hiP
  have heq := erdos1011_surplus_eq A B P hp
  rw [hW_eq,hsl_eq,hsur_eq] at heq
  unfold erdos1011MaskSize at heq
  have hsum : (∑ I ∈ A \ P, ((erdos1011Weight16 I : Int) - erdos1011CrossCount B I)) = 0 := by omega
  have hn : ∀ K ∈ A \ P, (erdos1011Weight16 K : Int) - erdos1011CrossCount B K ≤ 0 := by
    intro K hK
    have hk := Int.ofNat_le.mpr (hd.1 K (Finset.mem_sdiff.mp hK).1)
    unfold erdos1011MaskSize at hk
    omega
  have hi := Finset.mem_sdiff.mpr ⟨hI, hiP⟩
  have he := Finset.sum_erase_add (A \ P) (fun K => (erdos1011Weight16 K : Int) - erdos1011CrossCount B K) hi
  rw [hsum] at he
  have hn' : (∑ K ∈ (A \ P).erase I, ((erdos1011Weight16 K : Int) - erdos1011CrossCount B K)) ≤ 0 :=
    Finset.sum_nonpos (fun K hK => hn K (Finset.mem_of_mem_erase hK))
  have hni := hn I hi
  omega

#print axioms structured_slack_zero
theorem structured_no_exception_case {s t S : Nat} {U fams : List Nat}
    {A B P : Finset Nat} {capA capB : Nat}
    (hU : U.Nodup) (hA : ∀ I ∈ A, I ∈ U) (hB : ∀ I ∈ B, I ∈ U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hCA : A.card ≤ capA) (hCB : B.card ≤ capB)
    (hsur : (t : Int) ≤ erdos1011Surplus A B)
    (hW : erdos1011Weight P ≤ (t : Int))
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& S) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage s A) (hcovB : Erdos1011Coverage s B)
    (hrainA : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ A)
    (hrainB : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ B)
    (hcovS : ∀ v < s, S.testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& S) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& S) = 0 ∧ I &&& K ≠ 0)
    (hbit : ∀ j (hj : j < U.length), U[j] ^^^ (U[j] &&& S) = 0 →
      (structuredSubSMask U S).testBit j = true) :
    StructuredZeroExcessHyp s U fams t S t [] [] capA capB A B P := by
  classical
  obtain ⟨hw,hsl,hs,hothers,heq⟩ := structured_slack_zero hPA hDC hdom hsur hW
  have hPU : ∀ I ∈ P, I ∈ U := fun I hi => hA I (hPA hi)
  have hPcard : (P.card : Int) ≤ capA := by
    exact_mod_cast (Finset.card_le_card hPA).trans hCA
  have hother : ∀ I ∈ B, structuredHits P I = erdos1011Weight16 I := by
    intro I hi
    rw [structuredHits_eq_cross]
    have h := hothers I hi
    unfold structuredExcess at h
    omega
  refine {
    nodup := hU, memA := hA, memB := hB, memP := hPU, zero := by simp,
    degreeA := ?_, degreeB := ?_, capA' := hCA, capB' := hCB,
    hitCapA := ?_, hitCapB := ?_, wtA := ?_, wtB := ?_,
    covA := ?_, covB := ?_, rainA := hrainA, rainB := hrainB,
    subsetP := hPA, wtP := ?_, dom := ?_,
    excMember := ?_, excHits := ?_, nonSubS := ?_, tight := ?_, hitBig := ?_,
    covS := ?_, eq := ?_, hitBigB := ?_, minWit := structured_min_wit_of_model hB hbit hmin }
  · intro I hi; rw [structuredHits_eq_cross]; exact_mod_cast hDC.1 I hi
  · intro I hi; rw [structuredHits_eq_cross]; exact_mod_cast hDC.2 I hi
  · intro I hi; exact (structuredHits_le_card A I).trans (by exact_mod_cast hCA)
  · intro I hi; exact (structuredHits_le_card B I).trans (by exact_mod_cast hCB)
  · exact hsur.trans (structured_surplus_le_weightA A B hDC)
  · exact hsur.trans (structured_surplus_le_weightB A B hDC)
  · intro v hv
    obtain ⟨I,hi,hvI⟩ := hcovA v hv
    exact Finset.one_le_card.mpr ⟨I, Finset.mem_filter.mpr ⟨hi,hvI⟩⟩
  · intro v hv
    obtain ⟨I,hi,hvI⟩ := hcovB v hv
    exact Finset.one_le_card.mpr ⟨I, Finset.mem_filter.mpr ⟨hi,hvI⟩⟩
  · unfold erdos1011Weight erdos1011MaskSize at hw
    push_cast
    exact hw
  · intro I hi; rw [structuredHits_eq_cross]; exact_mod_cast hdom I hi
  · intro I hi e he; simp at he
  · intro I hi e he; simp at he
  · intro I hi he hN hIB
    have h0 := hothers I hIB
    have h1 := hNon I hIB (by simpa using hN)
    omega
  · intro I hi he _
    exact le_of_eq (hother I hi)
  · intro I hi
    have hc := structuredHits_le_card P I
    have hM : (capA : Int) ≤ max (max (U.length : Int) (capA : Int)) (capB : Int) := le_max_of_le_left (le_max_right _ _)
    omega
  · intro v hv hvS
    obtain ⟨I,hi,hsub,hvI⟩ := hcovS v hv hvS
    refine Finset.one_le_card.mpr ⟨I, Finset.mem_filter.mpr ⟨hi,?_⟩⟩
    simp [hsub,hvI]
  · intro I hi hn
    rw [structuredHits_eq_cross, heq I hi hn]
  · intro I hi
    have hc := structuredHits_le_card B I
    have hM := le_max_right (max (U.length : Int) (capA : Int)) (capB : Int)
    have hBcard : (B.card : Int) ≤ capB := by exact_mod_cast hCB
    omega

#print axioms structured_no_exception_case
end ProofLab.Erdos1011N41
