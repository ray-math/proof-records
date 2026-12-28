import ProofLab.Erdos1011LPSystemJunctionBounded
import ProofLab.Erdos1011LPGraphCoverRows
import ProofLab.Erdos1011LPGraphEdgeCount
import ProofLab.Erdos1011LPSelectedPrice

/- Assemble the graph-derived bounded LP rows for a selected tight package. -/
theorem erdos1011_lp_graph_junction
    {s ell alpha allow emax ext t : Nat}
    (hs : s ≤ 10) (hell : 5 ≤ ell) (hells : ell ≤ s)
    {K : SimpleGraph (Fin s)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin s))} {R J : Finset (Fin s)}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph s ell ≤ K)
    (hw : ∀ m, m < 2 ^ s → erdos1011Weight16 m = (erdos1011Decode s m).card)
    (hcap : ∀ I : Finset (Fin s), K.IsIndepSet (I : Set (Fin s)) → I.card ≤ alpha)
    (hpart : (erdos1011LPAllOrderedPairs s).Perm
      (erdos1011LPCycleOrderedPairs ell ++ erdos1011LPNonCloseCand s ell))
    (hedge : K.edgeFinset.card ≤ emax)
    (heallow : K.edgeFinset.card ≤ allow)
    (hcontra : allow < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hext1 : ext = 1 → ∀ e ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → erdos1011LPGraphEdge ell K e.1 e.2 = false)
    (hext2 : ext = 2 → ∀ e ∈ erdos1011CandPairs s ell,
      ∀ f ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → ell ≤ f.1 → e.1 < f.1 →
      e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      ¬ (erdos1011LPGraphEdge ell K e.1 e.2 = true ∧
        erdos1011LPGraphEdge ell K f.1 f.2 = true))
    (hB : B ⊆ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hP : P ⊆ erdos1011DecodeFamily s
      (erdos1011LPActualUniverse s ell alpha (erdos1011LPGraphEdge ell K)).toFinset)
    (hprice : ∀ U' : Finset (Finset (Fin s)), P ⊆ U' →
      U' ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha
        (erdos1011LPGraphEdge ell K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (ht : t ≤ Erdos1011.Packing.slack P B + 1)
    (htcover : 2 ≤ t → Erdos1011.Packing.slack P B ≤ t - 1)
    (hJ : K.IsIndepSet (J : Set (Fin s)))
    (hnonTight : ∀ I ∈ B, ¬ I ⊆ R → I.card < Erdos1011.supportHits P I)
    (hcov : ∀ v : Fin s, ∃ I ∈ B, v ∈ I)
    (hrich : ∀ c : Fin s → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I)
    (hclosed : ∀ x : Nat → Int,
      (∀ r ∈ erdos1011LPRows s ell alpha allow emax ext (erdos1011Encode s R) (erdos1011Encode s J) t,
        r.Satisfies x) →
      (∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
      (∀ r ∈ erdos1011LPRows s ell alpha allow emax ext (erdos1011Encode s R) (erdos1011Encode s J) t,
        ∀ p ∈ r.coeffs, p.1 < 4096) → False) : False := by
  have he := erdos1011_lp_edge_count_of_partition (by omega : 2 ≤ ell) hells hcyc hpart
  have hedge' : ((erdos1011CandPairs s ell).countP
        (fun e => erdos1011LPGraphEdge ell K e.1 e.2) : Int) ≤ (emax : Int) - ell := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := allow) hP hprice hsurp ht hw
    (by rwa [he]) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode s (erdos1011Encode s J) : Set (Fin s)) := by
    rwa [erdos1011_decode_encode]
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnonTight hcov hrich
  apply erdos1011_lp_false_of_bounded_conditions_and_system hs hell hells
    (erdos1011_lp_graph_triangle_rows (by omega) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' hext1 hext2
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrich col hc hcyc)
    (F := F) (hclosed := hclosed)
  intro ht2
  refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩
  have h := htcover ht2
  omega

#print axioms erdos1011_lp_graph_junction
