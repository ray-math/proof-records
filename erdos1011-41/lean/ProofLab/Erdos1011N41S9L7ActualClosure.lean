import ProofLab.Erdos1011N41ConditionalS9A5L7R511J405T1Assembly
import ProofLab.Erdos1011N41S9L7Model0Cut
import ProofLab.Erdos1011N41S9L7Model1Cut
import ProofLab.Erdos1011N41S9L7Model2Cut
import ProofLab.Erdos1011N41S9L7Model3Cut
import ProofLab.Erdos1011N41S9L7Model4Cut
import ProofLab.Erdos1011N41S9L7Model5Cut
import ProofLab.Erdos1011N41S9L7Model6Cut
import ProofLab.Erdos1011N41S9L7Model7Cut
import ProofLab.Erdos1011N41S9L7Model8Cut
import ProofLab.Erdos1011N41S9L7Model9Cut
import ProofLab.Erdos1011N41S9L7Model10Cut
import ProofLab.Erdos1011N41S9L7Model11Cut
import ProofLab.Erdos1011N41S9L7Model12Cut
import ProofLab.Erdos1011N41S9L7Model13Cut
import ProofLab.Erdos1011N41S9L7Model14Cut
import ProofLab.Erdos1011N41S9L7Model15Cut
import ProofLab.Erdos1011N41S9L7Model16Cut
import ProofLab.Erdos1011N41S9L7Model17Cut
import ProofLab.Erdos1011N41S9L7Model18Cut
import ProofLab.Erdos1011N41S9L7Model19Cut
import ProofLab.Erdos1011N41S9L7Model20Cut
import ProofLab.Erdos1011N41S9L7Model21Cut
import ProofLab.Erdos1011N41S9L7Model22Cut
import ProofLab.Erdos1011N41S9L7Model23Cut
import ProofLab.Erdos1011N41S9L7Model24Cut
import ProofLab.Erdos1011N41S9L7Model25Cut
import ProofLab.Erdos1011N41S9L7Model26Cut
import ProofLab.Erdos1011N41S9L7Model27Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem S9L7_actual_closure
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 9))} {R J : Finset (Fin 9)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 16)
    (hcyc : Erdos1011.cycleGraph 9 7 ≤ K)
    (hA : A ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 7 5 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 7 5 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 9 R = 511) (hJmask : erdos1011Encode 9 J = 405)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 9)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 7 5 (erdos1011LPGraphEdge 7 K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (hJ : K.IsIndepSet (J : Set (Fin 9)))
    (hcontra : 55 < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hcaps : K.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A B ≤ 41 →
      (erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15)
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) : False := by
  have hw := erdos1011_weight16_eq_card_decode_9
  have hpart : (erdos1011LPAllOrderedPairs 9).Perm
      (erdos1011LPCycleOrderedPairs 7 ++ erdos1011LPNonCloseCand 9 7) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 7) (by decide : 7 ≤ 9) hcyc hpart
  have hedge' : ((erdos1011CandPairs 9 7).countP (fun e => erdos1011LPGraphEdge 7 K e.1 e.2) : Int) ≤ (16 : Int)-7 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 55) (t := 1) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 9 (erdos1011Encode 9 J) : Set (Fin 9)) := by rwa [erdos1011_decode_encode]
  let F : List Nat := []
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 9) (ell := 7) (alpha := 5) (allow := 55) (emax := 16) (ext := 0) (t := 1) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (by omega) (by omega)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalS9L7Cuts = [noGoodRow S9L7Model0Bits, noGoodRow S9L7Model1Bits, noGoodRow S9L7Model2Bits, noGoodRow S9L7Model3Bits, noGoodRow S9L7Model4Bits, noGoodRow S9L7Model5Bits, noGoodRow S9L7Model6Bits, noGoodRow S9L7Model7Bits, noGoodRow S9L7Model8Bits, noGoodRow S9L7Model9Bits, noGoodRow S9L7Model10Bits, noGoodRow S9L7Model11Bits, noGoodRow S9L7Model12Bits, noGoodRow S9L7Model13Bits, noGoodRow S9L7Model14Bits, noGoodRow S9L7Model15Bits, noGoodRow S9L7Model16Bits, noGoodRow S9L7Model17Bits, noGoodRow S9L7Model18Bits, noGoodRow S9L7Model19Bits, noGoodRow S9L7Model20Bits, noGoodRow S9L7Model21Bits, noGoodRow S9L7Model22Bits, noGoodRow S9L7Model23Bits, noGoodRow S9L7Model24Bits, noGoodRow S9L7Model25Bits, noGoodRow S9L7Model26Bits, noGoodRow S9L7Model27Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalS9L7Cuts, r.Satisfies (erdos1011LPValuation 9 7 (erdos1011LPGraphEdge 7 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact S9L7Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model18_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model19_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model20_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model21_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model22_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model23_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model24_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model25_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model26_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L7Model27_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s9a5l7_R511J405t1_infeasible (erdos1011LPValuation 9 7 (erdos1011LPGraphEdge 7 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalS9L7Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms S9L7_actual_closure
end ProofLab.Erdos1011N41
