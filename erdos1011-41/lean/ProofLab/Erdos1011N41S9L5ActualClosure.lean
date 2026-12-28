import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Assembly
import ProofLab.Erdos1011N41S9L5Model0Cut
import ProofLab.Erdos1011N41S9L5Model1Cut
import ProofLab.Erdos1011N41S9L5Model2Cut
import ProofLab.Erdos1011N41S9L5Model3Cut
import ProofLab.Erdos1011N41S9L5Model4Cut
import ProofLab.Erdos1011N41S9L5Model5Cut
import ProofLab.Erdos1011N41S9L5Model6Cut
import ProofLab.Erdos1011N41S9L5Model7Cut
import ProofLab.Erdos1011N41S9L5Model8Cut
import ProofLab.Erdos1011N41S9L5Model9Cut
import ProofLab.Erdos1011N41S9L5Model10Cut
import ProofLab.Erdos1011N41S9L5Model11Cut
import ProofLab.Erdos1011N41S9L5Model12Cut
import ProofLab.Erdos1011N41S9L5Model13Cut
import ProofLab.Erdos1011N41S9L5Model14Cut
import ProofLab.Erdos1011N41S9L5Model15Cut
import ProofLab.Erdos1011N41S9L5Model16Cut
import ProofLab.Erdos1011N41S9L5Model17Cut
import ProofLab.Erdos1011N41S9L5Model18Cut
import ProofLab.Erdos1011N41S9L5Model19Cut
import ProofLab.Erdos1011N41S9L5Model20Cut
import ProofLab.Erdos1011N41S9L5Model21Cut
import ProofLab.Erdos1011N41S9L5Model22Cut
import ProofLab.Erdos1011N41S9L5Model23Cut
import ProofLab.Erdos1011N41S9L5Model24Cut
import ProofLab.Erdos1011N41S9L5Model25Cut
import ProofLab.Erdos1011N41S9L5Model26Cut
import ProofLab.Erdos1011N41S9L5Model27Cut
import ProofLab.Erdos1011N41S9L5Model28Cut
import ProofLab.Erdos1011N41S9L5Model29Cut
import ProofLab.Erdos1011N41S9L5Model30Cut
import ProofLab.Erdos1011N41S9L5Model31Cut
import ProofLab.Erdos1011N41S9L5Model32Cut
import ProofLab.Erdos1011N41S9L5Model33Cut
import ProofLab.Erdos1011N41S9L5Model34Cut
import ProofLab.Erdos1011N41S9L5Model35Cut
import ProofLab.Erdos1011N41S9L5Model36Cut
import ProofLab.Erdos1011N41S9L5Model37Cut
import ProofLab.Erdos1011N41S9L5Model38Cut
import ProofLab.Erdos1011N41S9L5Model39Cut
import ProofLab.Erdos1011N41S9L5Model40Cut
import ProofLab.Erdos1011N41S9L5Model41Cut
import ProofLab.Erdos1011N41S9L5Model42Cut
import ProofLab.Erdos1011N41S9L5Model43Cut
import ProofLab.Erdos1011N41S9L5Model44Cut
import ProofLab.Erdos1011N41S9L5Model45Cut
import ProofLab.Erdos1011N41S9L5Model46Cut
import ProofLab.Erdos1011N41S9L5Model47Cut
import ProofLab.Erdos1011N41S9L5Model48Cut
import ProofLab.Erdos1011N41S9L5Model49Cut
import ProofLab.Erdos1011N41S9L5Model50Cut
import ProofLab.Erdos1011N41S9L5Model51Cut
import ProofLab.Erdos1011N41S9L5Model52Cut
import ProofLab.Erdos1011N41S9L5Model53Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem S9L5_actual_closure
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 9))} {R J : Finset (Fin 9)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 16)
    (hcyc : Erdos1011.cycleGraph 9 5 ≤ K)
    (hA : A ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 9 R = 511) (hJmask : erdos1011Encode 9 J = 229)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 9)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K)).toFinset →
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
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 9 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hcyc hpart
  have hedge' : ((erdos1011CandPairs 9 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (16 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 55) (t := 1) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 9 (erdos1011Encode 9 J) : Set (Fin 9)) := by rwa [erdos1011_decode_encode]
  let F : List Nat := []
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 9) (ell := 5) (alpha := 5) (allow := 55) (emax := 16) (ext := 0) (t := 1) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (by omega) (by omega)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalS9L5Cuts = [noGoodRow S9L5Model0Bits, noGoodRow S9L5Model1Bits, noGoodRow S9L5Model2Bits, noGoodRow S9L5Model3Bits, noGoodRow S9L5Model4Bits, noGoodRow S9L5Model5Bits, noGoodRow S9L5Model6Bits, noGoodRow S9L5Model7Bits, noGoodRow S9L5Model8Bits, noGoodRow S9L5Model9Bits, noGoodRow S9L5Model10Bits, noGoodRow S9L5Model11Bits, noGoodRow S9L5Model12Bits, noGoodRow S9L5Model13Bits, noGoodRow S9L5Model14Bits, noGoodRow S9L5Model15Bits, noGoodRow S9L5Model16Bits, noGoodRow S9L5Model17Bits, noGoodRow S9L5Model18Bits, noGoodRow S9L5Model19Bits, noGoodRow S9L5Model20Bits, noGoodRow S9L5Model21Bits, noGoodRow S9L5Model22Bits, noGoodRow S9L5Model23Bits, noGoodRow S9L5Model24Bits, noGoodRow S9L5Model25Bits, noGoodRow S9L5Model26Bits, noGoodRow S9L5Model27Bits, noGoodRow S9L5Model28Bits, noGoodRow S9L5Model29Bits, noGoodRow S9L5Model30Bits, noGoodRow S9L5Model31Bits, noGoodRow S9L5Model32Bits, noGoodRow S9L5Model33Bits, noGoodRow S9L5Model34Bits, noGoodRow S9L5Model35Bits, noGoodRow S9L5Model36Bits, noGoodRow S9L5Model37Bits, noGoodRow S9L5Model38Bits, noGoodRow S9L5Model39Bits, noGoodRow S9L5Model40Bits, noGoodRow S9L5Model41Bits, noGoodRow S9L5Model42Bits, noGoodRow S9L5Model43Bits, noGoodRow S9L5Model44Bits, noGoodRow S9L5Model45Bits, noGoodRow S9L5Model46Bits, noGoodRow S9L5Model47Bits, noGoodRow S9L5Model48Bits, noGoodRow S9L5Model49Bits, noGoodRow S9L5Model50Bits, noGoodRow S9L5Model51Bits, noGoodRow S9L5Model52Bits, noGoodRow S9L5Model53Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalS9L5Cuts, r.Satisfies (erdos1011LPValuation 9 5 (erdos1011LPGraphEdge 5 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact S9L5Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model18_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model19_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model20_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model21_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model22_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model23_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model24_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model25_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model26_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model27_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model28_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model29_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model30_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model31_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model32_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model33_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model34_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model35_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model36_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model37_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model38_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model39_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model40_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model41_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model42_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model43_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model44_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model45_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model46_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model47_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model48_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model49_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model50_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model51_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model52_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact S9L5Model53_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s9a5l5_R511J229t1_infeasible (erdos1011LPValuation 9 5 (erdos1011LPGraphEdge 5 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalS9L5Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms S9L5_actual_closure
end ProofLab.Erdos1011N41
