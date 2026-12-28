import ProofLab.Erdos1011N41StructuredModelBridge
import ProofLab.Erdos1011N41R509E15Model12CaseSelection
namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem R509E15Model12_actual
    {K : SimpleGraph (Fin 10)} {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)}
    (hA : A ⊆ erdos1011DecodeFamily 10 erdos1011N41R509E15Model12U.toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 erdos1011N41R509E15Model12U.toFinset)
    (hEdges : ∀ i j : Fin 10, K.Adj i j → (i.val,j.val) ∈ erdos1011N41R509E15Model12Edges ∨ (j.val,i.val) ∈ erdos1011N41R509E15Model12Edges)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 509) (hJmask : erdos1011Encode 10 J = 229)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value
      (erdos1011DecodeFamily 10 erdos1011N41R509E15Model12U.toFinset) R J 3 10)
    (hsur : 57 ≤ Erdos1011.supportSurplus A B)
    (hcaps : Erdos1011.supportSurplus A B ≤ 57 →
      ((erdos1011EncodeFamily 10 A).card ≤ 14 ∧ (erdos1011EncodeFamily 10 B).card ≤ 15) ∨
      ((erdos1011EncodeFamily 10 A).card ≤ 15 ∧ (erdos1011EncodeFamily 10 B).card ≤ 14))
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) : False := by
  have hu : ∀ m ∈ erdos1011N41R509E15Model12U, m < 2^10 := by decide +kernel
  have hnodup : erdos1011N41R509E15Model12U.Nodup := by decide +kernel
  have hw := erdos1011_weight16_eq_card_decode_10
  have ha := structured_encode_family_mem hu hA
  have hb := structured_encode_family_mem hu hB
  have hrow : erdos1011Row erdos1011N41R509E15Model12U (erdos1011Encode 10 R) (erdos1011Encode 10 J) 3 10 ≤ 2*58 := by
    rw [hRmask,hJmask]
    decide +kernel
  have hwP := structured_weight_bound_row hnodup hu hw hprice hrow
  obtain ⟨hp,hd,hn,hc,hm⟩ := structured_encode_tight hw hPA hdom hmin hR hcov hnon
  rw [hRmask] at hn hc hm
  have hdc := erdos1011_encodeFamily_degreeCompatible hw hDC
  have hse := erdos1011_encodeFamily_surplus_eq hw (show 0 < Erdos1011.supportSurplus A B by omega)
  have hs : (57 : Int) ≤ erdos1011Surplus (erdos1011EncodeFamily 10 A) (erdos1011EncodeFamily 10 B) := by rw [hse]; omega
  have hca := erdos1011_encodeFamily_coverage hcovA
  have hcb := erdos1011_encodeFamily_coverage hcovB
  obtain ⟨F,hF,hv⟩ := hcb 1 (by decide)
  have hOut : ∀ I ∈ erdos1011N41R509E15Model12U, I.testBit 1 = true → I ^^^ (I &&& 509) ≠ 0 := by decide +kernel
  have hpos := hn F hF (hOut F (hb F hF) hv)
  have hwP' : erdos1011Weight (erdos1011EncodeFamily 10 P) ≤ (57 : Int)+1 := by omega
  obtain ⟨_,_,hseq,_,_,_⟩ := structured_slack_one hp hdc hd hs hwP' hF hpos
  have hsle : Erdos1011.supportSurplus A B ≤ 57 := by rw [hse] at hseq; omega
  have hcols : ∀ p ∈ erdos1011N41R509E15Model12FamWitnesses, ∀ v : Fin 10, p.2[v.val]! < 3 := by decide +kernel
  have hcols' : ∀ p ∈ erdos1011N41R509E15Model12FamWitnesses, ∀ v < 10, p.2[v]! < 3 := fun p hp v hv => hcols p hp ⟨v,hv⟩
  have hbitCheck : erdos1011N41R509E15Model12FamWitnesses.all (fun p => (List.range erdos1011N41R509E15Model12U.length).all (fun j =>
     decide (erdos1011IsRainbow 10 erdos1011N41R509E15Model12U[j]! p.2 = true → p.1.testBit j = true))) = true := by decide +kernel
  have hbit : ∀ p ∈ erdos1011N41R509E15Model12FamWitnesses, ∀ j (hj : j < erdos1011N41R509E15Model12U.length), erdos1011IsRainbow 10 erdos1011N41R509E15Model12U[j] p.2 = true → p.1.testBit j = true := by
    intro p hp j hj h
    have hh := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hbitCheck p hp) j (List.mem_range.mpr hj))
    exact hh (by rw [getElem!_pos erdos1011N41R509E15Model12U j hj]; exact h)
  have hproper := fun p hp => (erdos1011N41R509E15Model12_fams_witness.2 p hp).1
  have hra := structured_rainbow_family ha hEdges hrichA erdos1011N41R509E15Model12_fams_witness.1 hcols' hproper hbit
  have hrb := structured_rainbow_family hb hEdges hrichB erdos1011N41R509E15Model12_fams_witness.1 hcols' hproper hbit
  exact R509E15Model12_case_selection ha hb hp hdc (hcaps hsle) hs hwP hd hn hca hcb hra hrb hc hm

#print axioms R509E15Model12_actual
end ProofLab.Erdos1011N41
