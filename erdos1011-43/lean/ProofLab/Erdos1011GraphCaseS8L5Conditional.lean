import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011FamilyRelabelTight
import ProofLab.Erdos1011S8EqGraphJunction
import ProofLab.Erdos1011PriceS8L5Cover
import ProofLab.Erdos1011S8L5TypeDispatchConditional

/- Entire labelled graph case s=8, alpha≤5, five-cycle, edge cap 13,
   surplus allowance 40. Transport the selected tight package to a certified
   representative and discharge both ordinary and special equality types. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011_s8l5_graph_case_conditional
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 8))}
    (hmissing : ∀ k ∈ erdos1011S8L5MissingTypes, erdos1011OrdinaryS8L5Closed k.1 k.2.1 k.2.2)
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 8 5 ≤ K)
    (hcap : ∀ I : Finset (Fin 8), K.IsIndepSet (I : Set (Fin 8)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 13)
    (hA : A ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 8, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 8, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 40 := by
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
  have hw := erdos1011_weight16_eq_card_decode_8
  have hpart : (erdos1011LPAllOrderedPairs 8).Perm
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 8 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 8) hcyc hpart
  have hedge' : ((erdos1011CandPairs 8 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (13 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 40) (hPA.trans hA) hprice hsurp htle hw
    (by omega) (by rwa [he])
  have hnum : ∀ a b : Nat, 2 * (40 : Int) + 2 * t ≤
        (erdos1011Row (erdos1011CapUniverse 8 5 5) (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b : Int) + 2 * 13 :=
    fun a b => erdos1011_lp_price_bound hedge' (hprice' a b)
  have hRlt := erdos1011_encode_lt 8 R
  have hJlt := erdos1011_encode_lt 8 J
  have hJmem : erdos1011Encode 8 J ∈ erdos1011CapUniverse 8 5 5 :=
    (List.mem_filter.mp (erdos1011_lp_encode_actual_of_mem (hB hJB))).1
  have hsub : erdos1011Encode 8 J &&& erdos1011Encode 8 R = erdos1011Encode 8 J := by
    apply (erdos1011_decode_subset_iff hJlt hRlt).mp
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS8L5 (by omega) hJmem hsub
  have hbad : (erdos1011Encode 8 R,erdos1011Encode 8 J) ∈ erdos1011PriceS8L5Bad := by
    rcases hcase with hg | hb
    · exfalso
      have h := hnum a b
      unfold erdos1011PriceS8L5Limit at hg
      by_cases hRfull : erdos1011Encode 8 R = 255
      · rw [if_pos hRfull] at hg
        have hRu : R = Finset.univ := (erdos1011_encode_full_iff R).mp hRfull
        have ht : t = 1 := by simp [t,hRu]
        omega
      · rw [if_neg hRfull] at hg
        have ht := ht2 (fun h => hRfull ((erdos1011_encode_full_iff R).mpr h))
        omega
    · exact hb
  obtain ⟨q,hq,π,hπ,hπinv,hqR,hqJ⟩ := erdos1011PriceS8L5BadWitness _ hbad
  let K' := K.comap π.symm
  let A' := erdos1011RelabelFamily π A
  let B' := erdos1011RelabelFamily π B
  let P' := erdos1011RelabelFamily π P
  let R' := R.map π.toEmbedding
  let J' := J.map π.toEmbedding
  have hrq : erdos1011Encode 8 R' = q.1 := by
    rw [← erdos1011_relabel_encode]
    exact hqR
  have hjq : erdos1011Encode 8 J' = q.2 := by
    rw [← erdos1011_relabel_encode]
    exact hqJ
  have hUperm := erdos1011_capUniverse_relabel_perm (alpha := 5) π (by decide : 5 ≤ 8) hπ hπinv hw
  have hnumq : ∀ a b : Nat, a < 11 → b < 21 → 2 * (40 : Int) + 2 * t ≤
      (erdos1011Row (erdos1011CapUniverse 8 5 5) q.1 q.2 a b : Int) + 2 * 13 := by
    intro a b _ _
    rw [← hqR,← hqJ,erdos1011_relabel_row_same_universe π _ a b hRlt hJlt
      (fun i hi => (erdos1011_mem_capUniverse hi).1) hw hUperm]
    exact hnum a b
  have hqt : if q.1 = 255 then t = 1 else 2 ≤ t := by
    have hfull : q.1 = 255 ↔ R = Finset.univ := by
      rw [← hrq]
      exact (erdos1011_encode_full_iff R').trans (erdos1011_relabel_map_univ_iff π R)
    by_cases hqfull : q.1 = 255
    · simp [hqfull,t,hfull.mp hqfull]
    · simp [hqfull,ht2 (fun h => hqfull (hfull.mpr h))]
  have htype := erdos1011PriceS8L5TypeBoundType q t hq hqt hnumq
  have hdisp := erdos1011_s8l5_type_dispatch_conditional (q.1,q.2,t) htype hmissing
  have htri' := erdos1011_relabel_graph_triangleFree π htri
  have hcyc' := erdos1011_relabel_cycleGraph π (by decide : 5 ≤ 8) (by decide : 2 ≤ 5) hπ hcyc
  have hcap' := erdos1011_relabel_cap π hcap
  have heq := erdos1011_relabel_graph_edge_card π K
  have hedge'₂ : K'.edgeFinset.card ≤ 13 := by change (K.comap π.symm).edgeFinset.card ≤ 13; rwa [heq]
  have heallow' : K'.edgeFinset.card ≤ 40 := by omega
  have hc' : 40 < K'.edgeFinset.card + Erdos1011.supportSurplus A' B' := by
    change 40 < (K.comap π.symm).edgeFinset.card + Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B)
    rwa [heq,erdos1011_relabel_supportSurplus]
  have hUeq := erdos1011_lp_actual_family_relabel (alpha := 5) π (by decide : 2 ≤ 5) (by decide : 5 ≤ 8) hπ hcyc hw
  have hA' : A' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 5 5 (erdos1011LPGraphEdge 5 K')).toFinset := by
    rw [← hUeq]
    exact (erdos1011_relabel_family_subset π).mpr hA
  have hB' : B' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 5 5 (erdos1011LPGraphEdge 5 K')).toFinset := by
    rw [← hUeq]
    exact (erdos1011_relabel_family_subset π).mpr hB
  have hPA' : P' ⊆ A' := (erdos1011_relabel_family_subset π).mpr hPA
  have hprice'₂ := erdos1011_relabel_tight_prices π hprice
  rw [hUeq] at hprice'₂
  have hsurp' : Erdos1011.supportSurplus A' B' ≤ Erdos1011.supportWeight P' - Erdos1011.Packing.slack P' B' := by
    change Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) ≤
      Erdos1011.supportWeight (erdos1011RelabelFamily π P) - Erdos1011.Packing.slack (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B)
    rwa [erdos1011_relabel_supportSurplus,erdos1011_relabel_supportWeight,erdos1011_relabel_slack]
  have htle' : t ≤ Erdos1011.Packing.slack P' B' + 1 := by
    change t ≤ Erdos1011.Packing.slack (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B) + 1
    rwa [erdos1011_relabel_slack]
  have htcover' : 2 ≤ t → Erdos1011.Packing.slack P' B' ≤ t-1 := by
    change 2 ≤ t → Erdos1011.Packing.slack (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B) ≤ t-1
    rwa [erdos1011_relabel_slack]
  have hJB' : J' ∈ B' := Finset.mem_map.mpr ⟨J,hJB,rfl⟩
  have hJ' := ((erdos1011_lp_actual_family_iff (by decide : 2 ≤ 5) (by decide : 5 ≤ 8) hcyc' hw).mp (hB' hJB')).2.1
  have hnon' := erdos1011_relabel_nontight π hnon
  have hcovA' := erdos1011_relabel_coverage π hcovA
  have hcovB' := erdos1011_relabel_coverage π hcovB
  have hrichA' := erdos1011_relabel_rich π hrichA
  have hrichB' := erdos1011_relabel_rich π hrichB
  rcases hdisp with ho | hs | hs | hs
  · apply erdos1011_lp_graph_junction (ext := 0) (t := t) (by decide) (by decide) (by decide)
      htri' hcyc' hw hcap' hpart hedge'₂ heallow' hc' (by omega) (by omega)
      hB' (hPA'.trans hA') hprice'₂ hsurp' htle' htcover' hJ' hnon' hcovB' hrichB'
    rw [hrq,hjq]
    exact ho
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 127 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 101 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 2 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 5 5) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 34 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,8,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 34) (smax := 6)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 253 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 101 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 2 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 5 5) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 31 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,6,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 31) (smax := 3)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 255 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 101 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 1 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 5 5) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 30 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,6,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 30) (smax := 2)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2

#print axioms erdos1011_s8l5_graph_case_conditional
