import ProofLab.Erdos1011S8EqGraphRainbow
import ProofLab.Erdos1011S8EqSystemJunctionBounded
import ProofLab.Erdos1011LPGraphJunction

theorem erdos1011_s8eq_graph_junction
    {ell alpha allow emax t W smax : Nat}
    (hell : 5 ≤ ell) (hells : ell ≤ 8)
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 8))} {R J : Finset (Fin 8)}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 8 ell ≤ K)
    (hcap : ∀ I : Finset (Fin 8), K.IsIndepSet (I : Set (Fin 8)) → I.card ≤ alpha)
    (hpart : (erdos1011LPAllOrderedPairs 8).Perm
      (erdos1011LPCycleOrderedPairs ell ++ erdos1011LPNonCloseCand 8 ell))
    (hedge : K.edgeFinset.card ≤ emax)
    (heallow : K.edgeFinset.card ≤ allow)
    (hcontra : allow < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hA : A ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hPA : P ⊆ A)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hdom : ∀ I ∈ B, I.card ≤ Erdos1011.supportHits P I)
    (hmin : ∀ I ∈ P, ∃ L ∈ B, L ⊆ R ∧ ¬Disjoint I L)
    (hcovR : ∀ v ∈ R, ∃ L ∈ B, L ⊆ R ∧ v ∈ L)
    (hsing : ∀ v ∈ R, v ∉ J →
      Erdos1011.Packing.hitCount P (fun I j => decide (j ∈ I)) v ≤ J.card)
    (hJB : J ∈ B)
    (hprice : ∀ U' : Finset (Finset (Fin 8)), P ⊆ U' →
      U' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 ell alpha
        (erdos1011LPGraphEdge ell K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (ht : t ≤ Erdos1011.Packing.slack P B + 1)
    (htcover : 2 ≤ t → Erdos1011.Packing.slack P B ≤ t - 1)
    (hnonTight : ∀ I ∈ B, ¬ I ⊆ R → I.card < Erdos1011.supportHits P I)
    (hcovA : ∀ v : Fin 8, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 8, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I)
    (hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 ell alpha) (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b : Int) ≤ 2 * W + 1)
    (hsmax : W + emax ≤ allow + 1 + smax)
    (hclosed : ∀ x : Nat → Int,
      (∀ r ∈ erdos1011S8EqRows ell alpha allow emax (erdos1011Encode 8 R) (erdos1011Encode 8 J) t W smax, r.Satisfies x) →
      (∀ j, j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1)) →
      (∀ r ∈ erdos1011S8EqRows ell alpha allow emax (erdos1011Encode 8 R) (erdos1011Encode 8 J) t W smax,
        ∀ p ∈ r.coeffs, p.1 < 4096) → False) : False := by
  have hw := erdos1011_weight16_eq_card_decode_8
  have he := erdos1011_lp_edge_count_of_partition (by omega : 2 ≤ ell) hells hcyc hpart
  have hedge' : erdos1011S8EqPremise_hedge ell emax (erdos1011LPGraphEdge ell K) := by
    unfold erdos1011S8EqPremise_hedge
    omega
  have hP := hPA.trans hA
  have hprice' := erdos1011_lp_price_of_selected_package (allow := allow) hP hprice hsurp ht hw
    (by rwa [he]) (by rwa [he])
  have hJ : K.IsIndepSet (erdos1011Decode 8 (erdos1011Encode 8 J) : Set (Fin 8)) := by
    rw [erdos1011_decode_encode]
    exact ((erdos1011_lp_actual_family_iff (by omega : 2 ≤ ell) hells hcyc hw).mp (hB hJB)).2.1
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnonTight hcovB hrichB
  have hcover : erdos1011S8EqPremise_hcover ell alpha (erdos1011Encode 8 R) t (erdos1011LPGraphEdge ell K) F := by
    intro ht2
    refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩
    have h := htcover ht2
    omega
  have hAm := erdos1011_encodeFamily_actual hA
  have hBm := erdos1011_encodeFamily_actual hB
  have hPm := erdos1011_encodeFamily_actual hP
  have hPAm : erdos1011EncodeFamily 8 P ⊆ erdos1011EncodeFamily 8 A := Finset.image_subset_image hPA
  have hpos : 0 < Erdos1011.supportSurplus A B := by omega
  have hcon : erdos1011S8EqPremise_hcontra ell allow (erdos1011LPGraphEdge ell K)
      (erdos1011EncodeFamily 8 A) (erdos1011EncodeFamily 8 B) := by
    unfold erdos1011S8EqPremise_hcontra
    rw [erdos1011_encodeFamily_surplus_eq hw hpos]
    omega
  exact erdos1011_s8eq_false_of_bounded_conditions_and_system hell hells
    (erdos1011_lp_graph_triangle_rows (by omega) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge'
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ) (erdos1011_lp_graphEdge_close K)
    (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc) hcover
    (fun I hi => (hAm I hi).1) (fun I hi => (hBm I hi).1) (fun I hi => (hPm I hi).1)
    hPAm (fun I hi => (hAm I hi).2) (fun I hi => (hBm I hi).2)
    (erdos1011_encodeFamily_degreeCompatible hw hcompat)
    (erdos1011_encodeFamily_coverage hcovA) (erdos1011_encodeFamily_coverage hcovB)
    (erdos1011_s8eq_graph_family_rainbow hrichA) (erdos1011_s8eq_graph_family_rainbow hrichB)
    (by exact erdos1011_s8eq_selected_dom hdom) (erdos1011_s8eq_selected_min hmin)
    (erdos1011_s8eq_selected_covR hcovR) (erdos1011_s8eq_selected_nontight hnonTight)
    (erdos1011_s8eq_graph_qcrit hB hnonTight hrichB) hcon
    (Finset.mem_image.mpr ⟨J,hJB,rfl⟩) (erdos1011_s8eq_selected_singcap hsing)
    (erdos1011_s8eq_selected_priceW hP hprice) hWval hsmax hclosed

#print axioms erdos1011_s8eq_graph_junction
