import ProofLab.Erdos1011N41StructuredModelBridge
import ProofLab.Erdos1011N41S9L7Model26Leaf
import ProofLab.Erdos1011N41StructuredZeroSlack
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem S9L7Model26_actual
    {K : SimpleGraph (Fin 9)} {A B P : Finset (Finset (Fin 9))} {R J : Finset (Fin 9)}
    (hA : A ⊆ erdos1011DecodeFamily 9 erdos1011N41S9L7Model26U.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9 erdos1011N41S9L7Model26U.toFinset)
    (hEdges : ∀ i j : Fin 9, K.Adj i j → (i.val,j.val) ∈ erdos1011N41S9L7Model26Edges ∨ (j.val,i.val) ∈ erdos1011N41S9L7Model26Edges)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 9 R = 511) (hJmask : erdos1011Encode 9 J = 405)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value
      (erdos1011DecodeFamily 9 erdos1011N41S9L7Model26U.toFinset) R J 0 8)
    (hsur : 41 ≤ Erdos1011.supportSurplus A B)
    (hcaps : Erdos1011.supportSurplus A B ≤ 41 →
      (erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15)
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) : False := by
  have hu : ∀ m ∈ erdos1011N41S9L7Model26U, m < 2^9 := by decide +kernel
  have hnodup : erdos1011N41S9L7Model26U.Nodup := by decide +kernel
  have hw := erdos1011_weight16_eq_card_decode_9
  have ha := structured_encode_family_mem hu hA
  have hb := structured_encode_family_mem hu hB
  have hrow : erdos1011Row erdos1011N41S9L7Model26U (erdos1011Encode 9 R) (erdos1011Encode 9 J) 0 8 ≤ 2*41 := by
    rw [hRmask,hJmask]
    decide +kernel
  have hwP := structured_weight_bound_row hnodup hu hw hprice hrow
  obtain ⟨hp,hd,hn,hc,hm⟩ := structured_encode_tight hw hPA hdom hmin hR hcov hnon
  rw [hRmask] at hn hc hm
  have hdc := erdos1011_encodeFamily_degreeCompatible hw hDC
  have hse := erdos1011_encodeFamily_surplus_eq hw (show 0 < Erdos1011.supportSurplus A B by omega)
  have hs : (41 : Int) ≤ erdos1011Surplus (erdos1011EncodeFamily 9 A) (erdos1011EncodeFamily 9 B) := by rw [hse]; omega
  have hca := erdos1011_encodeFamily_coverage hcovA
  have hcb := erdos1011_encodeFamily_coverage hcovB
  obtain ⟨_,_,hseq,_,_⟩ := structured_slack_zero hp hdc hd hs hwP
  have hsle : Erdos1011.supportSurplus A B ≤ 41 := by rw [hse] at hseq; omega
  obtain ⟨hcapA,hcapB⟩ := hcaps hsle
  have hcols : ∀ p ∈ erdos1011N41S9L7Model26FamWitnesses, ∀ v : Fin 9, p.2[v.val]! < 3 := by decide +kernel
  have hcols' : ∀ p ∈ erdos1011N41S9L7Model26FamWitnesses, ∀ v < 9, p.2[v]! < 3 := fun p hp v hv => hcols p hp ⟨v,hv⟩
  have hbitCheck : erdos1011N41S9L7Model26FamWitnesses.all (fun p => (List.range erdos1011N41S9L7Model26U.length).all (fun j =>
     decide (erdos1011IsRainbow 9 erdos1011N41S9L7Model26U[j]! p.2 = true → p.1.testBit j = true))) = true := by decide +kernel
  have hbit : ∀ p ∈ erdos1011N41S9L7Model26FamWitnesses, ∀ j (hj : j < erdos1011N41S9L7Model26U.length), erdos1011IsRainbow 9 erdos1011N41S9L7Model26U[j] p.2 = true → p.1.testBit j = true := by
    intro p hp j hj h
    have hh := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hbitCheck p hp) j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41S9L7Model26U j hj]; exact h)
  have hproper := fun p hp => (erdos1011N41S9L7Model26_fams_witness.2 p hp).1
  have hra := structured_rainbow_family ha hEdges hrichA erdos1011N41S9L7Model26_fams_witness.1 hcols' hproper hbit
  have hrb := structured_rainbow_family hb hEdges hrichB erdos1011N41S9L7Model26_fams_witness.1 hcols' hproper hbit
  have hbitCheckS : (List.range erdos1011N41S9L7Model26U.length).all (fun j =>
      decide (erdos1011N41S9L7Model26U[j]! ^^^ (erdos1011N41S9L7Model26U[j]! &&& 511) = 0 → (structuredSubSMask erdos1011N41S9L7Model26U 511).testBit j = true)) = true := by decide +kernel
  have hbitS : ∀ j (hj : j < erdos1011N41S9L7Model26U.length), erdos1011N41S9L7Model26U[j] ^^^ (erdos1011N41S9L7Model26U[j] &&& 511) = 0 →
      (structuredSubSMask erdos1011N41S9L7Model26U 511).testBit j = true := by
    intro j hj h
    have hh := of_decide_eq_true (List.all_eq_true.mp hbitCheckS j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41S9L7Model26U j hj]; exact h)
  have hHyp : StructuredZeroExcessHyp 9 (erdos1011IndepMasks 9 erdos1011N41S9L7Model26Edges) erdos1011N41S9L7Model26Fams 41 511 41 [] [] 15 15
      (erdos1011EncodeFamily 9 A) (erdos1011EncodeFamily 9 B) (erdos1011EncodeFamily 9 P) := by
    rw [← erdos1011N41S9L7Model26_U_eq]
    exact structured_no_exception_case hnodup ha hb hp hdc hcapA hcapB hs hwP hd hn hca hcb hra hrb hc hm hbitS
  apply erdos1011N41S9L7StructuredM26_case0_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 9 erdos1011N41S9L7Model26Edges) (erdos1011EncodeFamily 9 A) (erdos1011EncodeFamily 9 B) (erdos1011EncodeFamily 9 P))
  · exact structured_zero_excess_all_rows hHyp
  · exact structuredIndVal_bounds _ _ _ hHyp.zero
  · have hix : (erdos1011StructuredRowsWithFams 9 erdos1011N41S9L7Model26Edges erdos1011N41S9L7Model26Fams 41 511 41 [] [] 15 15).all
       (fun r => r.coeffs.all fun p => p.1 < 256) = true := by decide +kernel
    intro r hr p hp
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hix r hr) p hp)


#print axioms S9L7Model26_actual
end ProofLab.Erdos1011N41
