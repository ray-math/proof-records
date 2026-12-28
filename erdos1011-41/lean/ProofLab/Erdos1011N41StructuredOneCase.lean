import ProofLab.Erdos1011N41StructuredIndex

namespace ProofLab.Erdos1011N41

theorem structured_one_case {s t S : Nat} {U fams : List Nat}
    {A B P : Finset Nat} {capA capB F : Nat}
    (hU : U.Nodup) (hA : ∀ I ∈ A, I ∈ U) (hB : ∀ I ∈ B, I ∈ U)
    (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hCA : A.card ≤ capA) (hCB : B.card ≤ capB)
    (hsur : (t : Int) ≤ erdos1011Surplus A B)
    (hW : erdos1011Weight P ≤ (t : Int)+1)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hF : F ∈ B) (hFpos : 0 < structuredExcess P F)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& S) ≠ 0 → 0 < structuredExcess P J)
    (hcovA : Erdos1011Coverage s A) (hcovB : Erdos1011Coverage s B)
    (hrainA : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ A)
    (hrainB : ∀ fam ∈ fams, ∃ j, j < U.length ∧ fam.testBit j = true ∧ U[j]! ∈ B)
    (hcovS : ∀ v < s, S.testBit v = true →
      ∃ J ∈ B, J ^^^ (J &&& S) = 0 ∧ J.testBit v = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& S) = 0 ∧ I &&& K ≠ 0)
    (hbit : ∀ j (hj : j < U.length), U[j] ^^^ (U[j] &&& S) = 0 →
      (structuredSubSMask U S).testBit j = true) :
    StructuredZeroExcessHyp s U fams t S (t+1) [F] [1] capA capB A B P := by
  classical
  obtain ⟨hw,hsl,hs,hFone,hothers,heq⟩ := structured_slack_one hPA hDC hdom hsur hW hF hFpos
  have hPU : ∀ I ∈ P, I ∈ U := fun I hi => hA I (hPA hi)
  have hPcard : (P.card : Int) ≤ capA := by
    exact_mod_cast (Finset.card_le_card hPA).trans hCA
  have hLookup : ∀ I : Nat, ([F].zip [1]).lookup I = if I = F then some 1 else none := by
    intro I
    by_cases hh : I = F <;> simp [hh]
  have hother : ∀ I ∈ B, I ≠ F → structuredHits P I = erdos1011Weight16 I := by
    intro I hi hf
    rw [structuredHits_eq_cross]
    have h := hothers I hi hf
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
  · intro I hi e he
    rw [hLookup] at he
    split at he <;> rename_i hh
    · subst I; exact hF
    · contradiction
  · intro I hi e he
    rw [hLookup] at he
    split at he <;> rename_i hh
    · subst I
      simp only [Option.some.injEq] at he
      subst e
      rw [structuredHits_eq_cross]
      unfold structuredExcess at hFone
      omega
    · contradiction
  · intro I hi he hN hIB
    rw [hLookup] at he
    have hh : I ≠ F := by intro h; simp [h] at he
    have h0 := hothers I hIB hh
    have h1 := hNon I hIB (by simpa using hN)
    omega
  · intro I hi he _
    rw [hLookup] at he
    have hh : I ≠ F := by intro h; simp [h] at he
    exact le_of_eq (hother I hi hh)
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


theorem structured_choose_R989_exception {U : List Nat} {A B P : Finset Nat}
    (hB : ∀ I ∈ B, I ∈ U) (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hsur : (52 : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ 53)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& 989) ≠ 0 → 0 < structuredExcess P J)
    (hcov : Erdos1011Coverage 10 B)
    (hOut : ∀ I ∈ U, (I.testBit 1 = true ∨ I.testBit 5 = true) → I ^^^ (I &&& 989) ≠ 0)
    (hCand : ∀ I ∈ U, I.testBit 1 = true → I.testBit 5 = true →
      I ∈ ([34,42,162,170,290,298] : List Nat)) :
    ∃ F ∈ B, F ∈ ([34,42,162,170,290,298] : List Nat) ∧ 0 < structuredExcess P F := by
  obtain ⟨F,hF,h1⟩ := hcov 1 (by decide)
  obtain ⟨K,hK,h5⟩ := hcov 5 (by decide)
  have hp := hNon F hF (hOut F (hB F hF) (Or.inl h1))
  have hk := hNon K hK (hOut K (hB K hK) (Or.inr h5))
  have hW' : erdos1011Weight P ≤ (52 : Int)+1 := by omega
  obtain ⟨_,_,_,_,hother,_⟩ := structured_slack_one hPA hDC hdom hsur hW' hF hp
  have he : K = F := by
    by_contra hn
    have hzero := hother K hK hn
    omega
  rw [he] at h5
  exact ⟨F,hF,hCand F (hB F hF) h1 h5,hp⟩

#print axioms structured_choose_R989_exception

#print axioms structured_one_case
end ProofLab.Erdos1011N41
