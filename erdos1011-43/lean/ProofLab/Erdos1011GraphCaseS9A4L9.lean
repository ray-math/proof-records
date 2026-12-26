import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011LPGraphJunction
import ProofLab.Erdos1011PriceS9A4L9Cover

set_option maxRecDepth 8192 in
theorem erdos1011_s9a4l9_graph_case
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 9))}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 9 ≤ K)
    (hcap : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 4)
    (hedge : K.edgeFinset.card ≤ 17)
    (hA : A ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 9 4 (erdos1011LPGraphEdge 9 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 9 4 (erdos1011LPGraphEdge 9 K)).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 57 := by
  classical
  by_contra! hc
  have hBne : B.Nonempty := by obtain ⟨I,hI,_⟩ := hcovB 0; exact ⟨I,hI⟩
  obtain ⟨P,R,J,hPA,hdom,hmin,hR,hJB,htight,hJR,hmax,hcovR,hnon,hsing,hprice,hsurp⟩ :=
    erdos1011_exists_tight_package hA hB hcompat hBne
  let t : Nat := if R = Finset.univ then 1 else Erdos1011.Packing.slack P B + 1
  have htle : t ≤ Erdos1011.Packing.slack P B + 1 := by dsimp [t]; split <;> omega
  have htcover : 2 ≤ t → Erdos1011.Packing.slack P B ≤ t - 1 := by
    dsimp [t]; split <;> omega
  obtain ⟨_,_,_,_,_,_,hslack⟩ := erdos1011_lp_outside_family hnon hcovB
  have ht2 : R ≠ Finset.univ → 2 ≤ t := by
    intro h
    simp [t,h]
    have hh := hslack h
    omega
  have hw := erdos1011_weight16_eq_card_decode_9
  have hpart : (erdos1011LPAllOrderedPairs 9).Perm
      (erdos1011LPCycleOrderedPairs 9 ++ erdos1011LPNonCloseCand 9 9) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 9) (by decide : 9 ≤ 9) hcyc hpart
  have hedge' : ((erdos1011CandPairs 9 9).countP (fun e => erdos1011LPGraphEdge 9 K e.1 e.2) : Int) ≤ (17 : Int)-9 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 57) (hPA.trans hA) hprice hsurp htle hw
    (by omega) (by rwa [he])
  have hnum : ∀ a b : Nat, 2 * (57 : Int) + 2 * t ≤
        (erdos1011Row (erdos1011CapUniverse 9 9 4) (erdos1011Encode 9 R) (erdos1011Encode 9 J) a b : Int) + 2 * 17 :=
    fun a b => erdos1011_lp_price_bound hedge' (hprice' a b)
  have hRlt := erdos1011_encode_lt 9 R
  have hJlt := erdos1011_encode_lt 9 J
  have hJmem : erdos1011Encode 9 J ∈ erdos1011CapUniverse 9 9 4 :=
    (List.mem_filter.mp (erdos1011_lp_encode_actual_of_mem (hB hJB))).1
  have hsub : erdos1011Encode 9 J &&& erdos1011Encode 9 R = erdos1011Encode 9 J := by
    apply (erdos1011_decode_subset_iff hJlt hRlt).mp
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS9A4L9 (by omega) hJmem hsub
  have hbad : (erdos1011Encode 9 R,erdos1011Encode 9 J) ∈ erdos1011PriceS9A4L9Bad := by
    rcases hcase with hg | hb
    · exfalso
      have h := hnum a b
      unfold erdos1011PriceS9A4L9Limit at hg
      by_cases hRfull : erdos1011Encode 9 R = 511
      · rw [if_pos hRfull] at hg
        have hRu : R = Finset.univ := (erdos1011_encode_full_iff R).mp hRfull
        have ht : t = 1 := by simp [t,hRu]
        omega
      · rw [if_neg hRfull] at hg
        have ht := ht2 (fun h => hRfull ((erdos1011_encode_full_iff R).mpr h))
        omega
    · exact hb
  exact List.not_mem_nil hbad

#print axioms erdos1011_s9a4l9_graph_case
