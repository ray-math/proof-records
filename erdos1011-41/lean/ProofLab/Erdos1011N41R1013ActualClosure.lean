import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Assembly
import ProofLab.Erdos1011N41R1013Model0Cut
import ProofLab.Erdos1011N41R1013Model1Cut
import ProofLab.Erdos1011N41R1013Model2Cut
import ProofLab.Erdos1011N41R1013Model3Cut
import ProofLab.Erdos1011N41R1013Model4Cut
import ProofLab.Erdos1011N41R1013Model5Cut
import ProofLab.Erdos1011N41R1013Model6Cut
import ProofLab.Erdos1011N41R1013Model7Cut
import ProofLab.Erdos1011N41R1013Model8Cut
import ProofLab.Erdos1011N41R1013Model9Cut
import ProofLab.Erdos1011N41R1013Model10Cut
import ProofLab.Erdos1011N41R1013Model11Cut
import ProofLab.Erdos1011N41R1013Model12Cut
import ProofLab.Erdos1011N41R1013Model13Cut
import ProofLab.Erdos1011N41R1013Model14Cut
import ProofLab.Erdos1011N41R1013Model15Cut
import ProofLab.Erdos1011N41R1013Model16Cut
import ProofLab.Erdos1011N41R1013Model17Cut
import ProofLab.Erdos1011N41R1013Model18Cut
import ProofLab.Erdos1011N41R1013Model19Cut
import ProofLab.Erdos1011N41R1013Model20Cut
import ProofLab.Erdos1011N41R1013Model21Cut
import ProofLab.Erdos1011N41R1013Model22Cut
import ProofLab.Erdos1011N41R1013Model23Cut
import ProofLab.Erdos1011N41R1013Model24Cut
import ProofLab.Erdos1011N41R1013Model25Cut
import ProofLab.Erdos1011N41R1013Model26Cut
import ProofLab.Erdos1011N41R1013Model27Cut
import ProofLab.Erdos1011N41R1013Model28Cut
import ProofLab.Erdos1011N41R1013Model29Cut
import ProofLab.Erdos1011N41R1013Model30Cut
import ProofLab.Erdos1011N41R1013Model31Cut
import ProofLab.Erdos1011N41R1013Model32Cut
import ProofLab.Erdos1011N41R1013Model33Cut
import ProofLab.Erdos1011N41R1013Model34Cut
import ProofLab.Erdos1011N41R1013Model35Cut
import ProofLab.Erdos1011N41R1013Model36Cut
import ProofLab.Erdos1011N41R1013Model37Cut
import ProofLab.Erdos1011N41R1013Model38Cut
import ProofLab.Erdos1011N41R1013Model39Cut
import ProofLab.Erdos1011N41R1013Model40Cut
import ProofLab.Erdos1011N41R1013Model41Cut
import ProofLab.Erdos1011N41R1013Model42Cut
import ProofLab.Erdos1011N41R1013Model43Cut
import ProofLab.Erdos1011N41R1013Model44Cut
import ProofLab.Erdos1011N41R1013Model45Cut
import ProofLab.Erdos1011N41R1013Model46Cut
import ProofLab.Erdos1011N41R1013Model47Cut
import ProofLab.Erdos1011N41R1013Model48Cut
import ProofLab.Erdos1011N41R1013Model49Cut
import ProofLab.Erdos1011N41R1013Model50Cut
import ProofLab.Erdos1011N41R1013Model51Cut
import ProofLab.Erdos1011N41R1013Model52Cut
import ProofLab.Erdos1011N41R1013Model53Cut
import ProofLab.Erdos1011N41R1013Model54Cut
import ProofLab.Erdos1011N41R1013Model55Cut
import ProofLab.Erdos1011N41R1013Model56Cut
import ProofLab.Erdos1011N41R1013Model57Cut
import ProofLab.Erdos1011N41R1013Model58Cut
import ProofLab.Erdos1011N41R1013Model59Cut
import ProofLab.Erdos1011N41R1013Model60Cut
import ProofLab.Erdos1011N41R1013Model61Cut
import ProofLab.Erdos1011N41R1013Model62Cut
import ProofLab.Erdos1011N41R1013Model63Cut
import ProofLab.Erdos1011N41R1013Model64Cut
import ProofLab.Erdos1011N41R1013Model65Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem R1013_actual_closure
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 21)
    (hcyc : Erdos1011.cycleGraph 10 7 ≤ K)
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 7 5 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 7 5 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 1013) (hJmask : erdos1011Encode 10 J = 405)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 10)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 7 5 (erdos1011LPGraphEdge 7 K)).toFinset →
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
      (erdos1011LPCycleOrderedPairs 7 ++ erdos1011LPNonCloseCand 10 7) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) hcyc hpart
  have hedge' : ((erdos1011CandPairs 10 7).countP (fun e => erdos1011LPGraphEdge 7 K e.1 e.2) : Int) ≤ (21 : Int)-7 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 71) (t := 2) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 10 (erdos1011Encode 10 J) : Set (Fin 10)) := by rwa [erdos1011_decode_encode]
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnon hcovB hrichB
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 10) (ell := 7) (alpha := 5) (allow := 71) (emax := 21) (ext := 0) (t := 2) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (by omega) (by omega)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalR1013Cuts = [noGoodRow R1013Model0Bits, noGoodRow R1013Model1Bits, noGoodRow R1013Model2Bits, noGoodRow R1013Model3Bits, noGoodRow R1013Model4Bits, noGoodRow R1013Model5Bits, noGoodRow R1013Model6Bits, noGoodRow R1013Model7Bits, noGoodRow R1013Model8Bits, noGoodRow R1013Model9Bits, noGoodRow R1013Model10Bits, noGoodRow R1013Model11Bits, noGoodRow R1013Model12Bits, noGoodRow R1013Model13Bits, noGoodRow R1013Model14Bits, noGoodRow R1013Model15Bits, noGoodRow R1013Model16Bits, noGoodRow R1013Model17Bits, noGoodRow R1013Model18Bits, noGoodRow R1013Model19Bits, noGoodRow R1013Model20Bits, noGoodRow R1013Model21Bits, noGoodRow R1013Model22Bits, noGoodRow R1013Model23Bits, noGoodRow R1013Model24Bits, noGoodRow R1013Model25Bits, noGoodRow R1013Model26Bits, noGoodRow R1013Model27Bits, noGoodRow R1013Model28Bits, noGoodRow R1013Model29Bits, noGoodRow R1013Model30Bits, noGoodRow R1013Model31Bits, noGoodRow R1013Model32Bits, noGoodRow R1013Model33Bits, noGoodRow R1013Model34Bits, noGoodRow R1013Model35Bits, noGoodRow R1013Model36Bits, noGoodRow R1013Model37Bits, noGoodRow R1013Model38Bits, noGoodRow R1013Model39Bits, noGoodRow R1013Model40Bits, noGoodRow R1013Model41Bits, noGoodRow R1013Model42Bits, noGoodRow R1013Model43Bits, noGoodRow R1013Model44Bits, noGoodRow R1013Model45Bits, noGoodRow R1013Model46Bits, noGoodRow R1013Model47Bits, noGoodRow R1013Model48Bits, noGoodRow R1013Model49Bits, noGoodRow R1013Model50Bits, noGoodRow R1013Model51Bits, noGoodRow R1013Model52Bits, noGoodRow R1013Model53Bits, noGoodRow R1013Model54Bits, noGoodRow R1013Model55Bits, noGoodRow R1013Model56Bits, noGoodRow R1013Model57Bits, noGoodRow R1013Model58Bits, noGoodRow R1013Model59Bits, noGoodRow R1013Model60Bits, noGoodRow R1013Model61Bits, noGoodRow R1013Model62Bits, noGoodRow R1013Model63Bits, noGoodRow R1013Model64Bits, noGoodRow R1013Model65Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalR1013Cuts, r.Satisfies (erdos1011LPValuation 10 7 (erdos1011LPGraphEdge 7 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact R1013Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model18_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model19_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model20_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model21_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model22_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model23_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model24_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model25_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model26_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model27_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model28_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model29_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model30_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model31_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model32_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model33_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model34_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model35_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model36_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model37_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model38_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model39_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model40_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model41_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model42_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model43_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model44_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model45_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model46_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model47_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model48_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model49_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model50_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model51_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model52_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model53_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model54_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model55_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model56_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model57_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model58_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model59_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model60_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model61_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model62_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model63_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model64_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R1013Model65_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s10a5l7_R1013J405t2_infeasible (erdos1011LPValuation 10 7 (erdos1011LPGraphEdge 7 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalR1013Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms R1013_actual_closure
end ProofLab.Erdos1011N41
