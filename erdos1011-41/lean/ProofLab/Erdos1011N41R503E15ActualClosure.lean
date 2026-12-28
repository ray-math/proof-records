import ProofLab.Erdos1011LPExterior
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Assembly
import ProofLab.Erdos1011N41R503E15Model0Cut
import ProofLab.Erdos1011N41R503E15Model1Cut
import ProofLab.Erdos1011N41R503E15Model2Cut
import ProofLab.Erdos1011N41R503E15Model3Cut
import ProofLab.Erdos1011N41R503E15Model4Cut
import ProofLab.Erdos1011N41R503E15Model5Cut
import ProofLab.Erdos1011N41R503E15Model6Cut
import ProofLab.Erdos1011N41R503E15Model7Cut
import ProofLab.Erdos1011N41R503E15Model8Cut
import ProofLab.Erdos1011N41R503E15Model9Cut
import ProofLab.Erdos1011N41R503E15Model10Cut
import ProofLab.Erdos1011N41R503E15Model11Cut
import ProofLab.Erdos1011N41R503E15Model12Cut
import ProofLab.Erdos1011N41R503E15Model13Cut
import ProofLab.Erdos1011N41R503E15Model14Cut
import ProofLab.Erdos1011N41R503E15Model15Cut
import ProofLab.Erdos1011N41R503E15Model16Cut
import ProofLab.Erdos1011N41R503E15Model17Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem R503E15_actual_closure
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6)
    (hedge : K.edgeFinset.card ≤ 19)
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    (hext : Erdos1011ExteriorEdgeless 7 K)
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 7 6 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 7 6 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 503) (hJmask : erdos1011Encode 10 J = 405)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 10)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 7 6 (erdos1011LPGraphEdge 7 K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (hslack : Erdos1011.Packing.slack P B = 1)
    (hJ : K.IsIndepSet (J : Set (Fin 10)))
    (hcontra : 71 < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hcaps : K.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A B ≤ 57 →
      ((erdos1011EncodeFamily 10 A).card ≤ 14 ∧ (erdos1011EncodeFamily 10 B).card ≤ 15) ∨
      ((erdos1011EncodeFamily 10 A).card ≤ 15 ∧ (erdos1011EncodeFamily 10 B).card ≤ 14))
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) : False := by
  have hw := erdos1011_weight16_eq_card_decode_10
  have hpart : (erdos1011LPAllOrderedPairs 10).Perm
      (erdos1011LPCycleOrderedPairs 7 ++ erdos1011LPNonCloseCand 10 7) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) hcyc hpart
  have hedge' : ((erdos1011CandPairs 10 7).countP (fun e => erdos1011LPGraphEdge 7 K e.1 e.2) : Int) ≤ (19 : Int)-7 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 71) (t := 2) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 10 (erdos1011Encode 10 J) : Set (Fin 10)) := by rwa [erdos1011_decode_encode]
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnon hcovB hrichB
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 10) (ell := 7) (alpha := 6) (allow := 71) (emax := 19) (ext := 1) (t := 2) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (fun _ => erdos1011_exterior_edgeless_rows hext) (by omega)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalR503E15Cuts = [noGoodRow R503E15Model0Bits, noGoodRow R503E15Model1Bits, noGoodRow R503E15Model2Bits, noGoodRow R503E15Model3Bits, noGoodRow R503E15Model4Bits, noGoodRow R503E15Model5Bits, noGoodRow R503E15Model6Bits, noGoodRow R503E15Model7Bits, noGoodRow R503E15Model8Bits, noGoodRow R503E15Model9Bits, noGoodRow R503E15Model10Bits, noGoodRow R503E15Model11Bits, noGoodRow R503E15Model12Bits, noGoodRow R503E15Model13Bits, noGoodRow R503E15Model14Bits, noGoodRow R503E15Model15Bits, noGoodRow R503E15Model16Bits, noGoodRow R503E15Model17Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalR503E15Cuts, r.Satisfies (erdos1011LPValuation 10 7 (erdos1011LPGraphEdge 7 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact R503E15Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R503E15Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_infeasible (erdos1011LPValuation 10 7 (erdos1011LPGraphEdge 7 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalR503E15Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms R503E15_actual_closure
end ProofLab.Erdos1011N41
