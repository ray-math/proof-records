import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Assembly
import ProofLab.Erdos1011N41R255Model0Cut
import ProofLab.Erdos1011N41R255Model1Cut
import ProofLab.Erdos1011N41R255Model2Cut
import ProofLab.Erdos1011N41R255Model3Cut
import ProofLab.Erdos1011N41R255Model4Cut
import ProofLab.Erdos1011N41R255Model5Cut
import ProofLab.Erdos1011N41R255Model6Cut
import ProofLab.Erdos1011N41R255Model7Cut
import ProofLab.Erdos1011N41R255Model8Cut
import ProofLab.Erdos1011N41R255Model9Cut
import ProofLab.Erdos1011N41R255Model10Cut
import ProofLab.Erdos1011N41R255Model11Cut
import ProofLab.Erdos1011N41R255Model12Cut
import ProofLab.Erdos1011N41R255Model13Cut
import ProofLab.Erdos1011N41R255Model14Cut
import ProofLab.Erdos1011N41R255Model15Cut
import ProofLab.Erdos1011N41R255Model16Cut
import ProofLab.Erdos1011N41R255Model17Cut
import ProofLab.Erdos1011N41R255Model18Cut
import ProofLab.Erdos1011N41R255Model19Cut
import ProofLab.Erdos1011N41R255Model20Cut
import ProofLab.Erdos1011N41R255Model21Cut
import ProofLab.Erdos1011N41R255Model22Cut
import ProofLab.Erdos1011N41R255Model23Cut
import ProofLab.Erdos1011N41R255Model24Cut
import ProofLab.Erdos1011N41R255Model25Cut
import ProofLab.Erdos1011N41R255Model26Cut
import ProofLab.Erdos1011N41R255Model27Cut
import ProofLab.Erdos1011N41R255Model28Cut
import ProofLab.Erdos1011N41R255Model29Cut
import ProofLab.Erdos1011N41R255Model30Cut
import ProofLab.Erdos1011N41R255Model31Cut
import ProofLab.Erdos1011N41R255Model32Cut
import ProofLab.Erdos1011N41R255Model33Cut
import ProofLab.Erdos1011N41R255Model34Cut
import ProofLab.Erdos1011N41R255Model35Cut
import ProofLab.Erdos1011N41R255Model36Cut
import ProofLab.Erdos1011N41R255Model37Cut
import ProofLab.Erdos1011N41R255Model38Cut
import ProofLab.Erdos1011N41R255Model39Cut
import ProofLab.Erdos1011N41R255Model40Cut
import ProofLab.Erdos1011N41R255Model41Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem R255_actual_closure
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 21)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 255) (hJmask : erdos1011Encode 10 J = 229)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 10)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 5 5 (erdos1011LPGraphEdge 5 K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hsurp : Erdos1011.supportSurplus A B ≤ Erdos1011.supportWeight P - Erdos1011.Packing.slack P B)
    (hslack : Erdos1011.Packing.slack P B = 1)
    (hJ : K.IsIndepSet (J : Set (Fin 10)))
    (hcontra : 71 < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hcaps : K.edgeFinset.card ≤ 20 → Erdos1011.supportSurplus A B ≤ 52 →
      ((erdos1011EncodeFamily 10 A).card ≤ 14 ∧ (erdos1011EncodeFamily 10 B).card ≤ 15) ∨
      ((erdos1011EncodeFamily 10 A).card ≤ 15 ∧ (erdos1011EncodeFamily 10 B).card ≤ 14))
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) : False := by
  have hw := erdos1011_weight16_eq_card_decode_10
  have hpart : (erdos1011LPAllOrderedPairs 10).Perm
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 10 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hpart
  have hedge' : ((erdos1011CandPairs 10 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (21 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 71) (t := 2) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 10 (erdos1011Encode 10 J) : Set (Fin 10)) := by rwa [erdos1011_decode_encode]
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnon hcovB hrichB
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 10) (ell := 5) (alpha := 5) (allow := 71) (emax := 21) (ext := 0) (t := 2) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (by omega) (by omega)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalR255Cuts = [noGoodRow R255Model0Bits, noGoodRow R255Model1Bits, noGoodRow R255Model2Bits, noGoodRow R255Model3Bits, noGoodRow R255Model4Bits, noGoodRow R255Model5Bits, noGoodRow R255Model6Bits, noGoodRow R255Model7Bits, noGoodRow R255Model8Bits, noGoodRow R255Model9Bits, noGoodRow R255Model10Bits, noGoodRow R255Model11Bits, noGoodRow R255Model12Bits, noGoodRow R255Model13Bits, noGoodRow R255Model14Bits, noGoodRow R255Model15Bits, noGoodRow R255Model16Bits, noGoodRow R255Model17Bits, noGoodRow R255Model18Bits, noGoodRow R255Model19Bits, noGoodRow R255Model20Bits, noGoodRow R255Model21Bits, noGoodRow R255Model22Bits, noGoodRow R255Model23Bits, noGoodRow R255Model24Bits, noGoodRow R255Model25Bits, noGoodRow R255Model26Bits, noGoodRow R255Model27Bits, noGoodRow R255Model28Bits, noGoodRow R255Model29Bits, noGoodRow R255Model30Bits, noGoodRow R255Model31Bits, noGoodRow R255Model32Bits, noGoodRow R255Model33Bits, noGoodRow R255Model34Bits, noGoodRow R255Model35Bits, noGoodRow R255Model36Bits, noGoodRow R255Model37Bits, noGoodRow R255Model38Bits, noGoodRow R255Model39Bits, noGoodRow R255Model40Bits, noGoodRow R255Model41Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalR255Cuts, r.Satisfies (erdos1011LPValuation 10 5 (erdos1011LPGraphEdge 5 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact R255Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model18_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model19_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model20_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model21_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model22_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model23_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model24_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model25_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model26_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model27_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model28_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model29_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model30_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model31_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model32_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model33_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model34_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model35_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model36_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model37_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model38_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model39_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model40_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255Model41_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s10a5l5_R255J229t2_infeasible (erdos1011LPValuation 10 5 (erdos1011LPGraphEdge 5 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalR255Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms R255_actual_closure
end ProofLab.Erdos1011N41
