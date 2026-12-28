import ProofLab.Erdos1011LPExterior
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Assembly
import ProofLab.Erdos1011N41R255E15Model0Cut
import ProofLab.Erdos1011N41R255E15Model1Cut
import ProofLab.Erdos1011N41R255E15Model2Cut
import ProofLab.Erdos1011N41R255E15Model3Cut
import ProofLab.Erdos1011N41R255E15Model4Cut
import ProofLab.Erdos1011N41R255E15Model5Cut
import ProofLab.Erdos1011N41R255E15Model6Cut
import ProofLab.Erdos1011N41R255E15Model7Cut
import ProofLab.Erdos1011N41R255E15Model8Cut
import ProofLab.Erdos1011N41R255E15Model9Cut
import ProofLab.Erdos1011N41R255E15Model10Cut
import ProofLab.Erdos1011N41R255E15Model11Cut
import ProofLab.Erdos1011N41R255E15Model12Cut
import ProofLab.Erdos1011N41R255E15Model13Cut
import ProofLab.Erdos1011N41R255E15Model14Cut
import ProofLab.Erdos1011N41R255E15Model15Cut
import ProofLab.Erdos1011N41R255E15Model16Cut
import ProofLab.Erdos1011N41R255E15Model17Cut
import ProofLab.Erdos1011N41R255E15Model18Cut
import ProofLab.Erdos1011N41R255E15Model19Cut
import ProofLab.Erdos1011N41R255E15Model20Cut
import ProofLab.Erdos1011N41R255E15Model21Cut
import ProofLab.Erdos1011N41R255E15Model22Cut
import ProofLab.Erdos1011N41R255E15Model23Cut
import ProofLab.Erdos1011N41R255E15Model24Cut
import ProofLab.Erdos1011N41R255E15Model25Cut
import ProofLab.Erdos1011N41R255E15Model26Cut
import ProofLab.Erdos1011N41R255E15Model27Cut
import ProofLab.Erdos1011N41R255E15Model28Cut
import ProofLab.Erdos1011N41R255E15Model29Cut
import ProofLab.Erdos1011N41R255E15Model30Cut
import ProofLab.Erdos1011N41R255E15Model31Cut
import ProofLab.Erdos1011N41R255E15Model32Cut
import ProofLab.Erdos1011N41R255E15Model33Cut
import ProofLab.Erdos1011N41R255E15Model34Cut
import ProofLab.Erdos1011N41R255E15Model35Cut
import ProofLab.Erdos1011N41R255E15Model36Cut
import ProofLab.Erdos1011N41R255E15Model37Cut
import ProofLab.Erdos1011N41R255E15Model38Cut
import ProofLab.Erdos1011N41R255E15Model39Cut
import ProofLab.Erdos1011N41R255E15Model40Cut
import ProofLab.Erdos1011N41R255E15Model41Cut
import ProofLab.Erdos1011N41R255E15Model42Cut
import ProofLab.Erdos1011N41R255E15Model43Cut
import ProofLab.Erdos1011N41R255E15Model44Cut
import ProofLab.Erdos1011N41R255E15Model45Cut
import ProofLab.Erdos1011N41R255E15Model46Cut
import ProofLab.Erdos1011N41R255E15Model47Cut
import ProofLab.Erdos1011N41R255E15Model48Cut
import ProofLab.Erdos1011N41R255E15Model49Cut
import ProofLab.Erdos1011N41R255E15Model50Cut
import ProofLab.Erdos1011N41R255E15Model51Cut
import ProofLab.Erdos1011N41R255E15Model52Cut
import ProofLab.Erdos1011N41R255E15Model53Cut
import ProofLab.Erdos1011N41R255E15Model54Cut
import ProofLab.Erdos1011N41R255E15Model55Cut
import ProofLab.Erdos1011N41R255E15Model56Cut
import ProofLab.Erdos1011N41R255E15Model57Cut
import ProofLab.Erdos1011N41R255E15Model58Cut
import ProofLab.Erdos1011N41R255E15Model59Cut
import ProofLab.Erdos1011N41R255E15Model60Cut
import ProofLab.Erdos1011N41R255E15Model61Cut
import ProofLab.Erdos1011N41R255E15Model62Cut
import ProofLab.Erdos1011N41R255E15Model63Cut
import ProofLab.Erdos1011N41R255E15Model64Cut
import ProofLab.Erdos1011N41R255E15Model65Cut
import ProofLab.Erdos1011N41R255E15Model66Cut
import ProofLab.Erdos1011N41R255E15Model67Cut
import ProofLab.Erdos1011N41R255E15Model68Cut
import ProofLab.Erdos1011N41R255E15Model69Cut
import ProofLab.Erdos1011N41R255E15Model70Cut
import ProofLab.Erdos1011N41R255E15Model71Cut
import ProofLab.Erdos1011N41R255E15Model72Cut
import ProofLab.Erdos1011N41R255E15Model73Cut
import ProofLab.Erdos1011N41R255E15Model74Cut
import ProofLab.Erdos1011N41R255E15Model75Cut
import ProofLab.Erdos1011N41R255E15Model76Cut
import ProofLab.Erdos1011N41R255E15Model77Cut
import ProofLab.Erdos1011N41R255E15Model78Cut
import ProofLab.Erdos1011N41R255E15Model79Cut
import ProofLab.Erdos1011N41R255E15Model80Cut
import ProofLab.Erdos1011N41R255E15Model81Cut
import ProofLab.Erdos1011N41R255E15Model82Cut
import ProofLab.Erdos1011N41R255E15Model83Cut
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem R255E15_actual_closure
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)}
    (htri : K.CliqueFree 3)
    (hcap : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6)
    (hedge : K.edgeFinset.card ≤ 19)
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hext : Erdos1011ExteriorNoMatching 5 K)
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 255) (hJmask : erdos1011Encode 10 J = 229)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 10)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K)).toFinset →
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
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 10 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hpart
  have hedge' : ((erdos1011CandPairs 10 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (19 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 71) (t := 2) (hPA.trans hA) hprice hsurp (by omega) hw
    (by omega) (by rwa [he])
  have hJ' : K.IsIndepSet (erdos1011Decode 10 (erdos1011Encode 10 J) : Set (Fin 10)) := by rwa [erdos1011_decode_encode]
  obtain ⟨F,hFcount,hFind,hFcov,hFrainbow⟩ := erdos1011_lp_graph_cover_rows hB hnon hcovB hrichB
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded (s := 10) (ell := 5) (alpha := 6) (allow := 71) (emax := 19) (ext := 2) (t := 2) (F := F)
    (by decide) (by decide) (by decide)
    (erdos1011_lp_graph_triangle_rows (by decide) htri hcyc)
    (erdos1011_lp_graph_alpha_rows hw hcap) hedge' (by omega) (fun _ => erdos1011_exterior_noMatching_rows hext)
    (fun a _ b _ => hprice' a b) (erdos1011_lp_graph_J_rows hJ')
    (erdos1011_lp_graphEdge_close K) (fun col hc hcyc _ _ => erdos1011_lp_graph_rainbow_rows hB hrichB col hc hcyc)
    (by intro ht; refine ⟨?_,hFind,hFcov,fun col hc hcyc _ _ => hFrainbow col hc hcyc⟩; omega)
  rw [hRmask,hJmask] at hrows
  have hcuts : n41ConditionalR255E15Cuts = [noGoodRow R255E15Model0Bits, noGoodRow R255E15Model1Bits, noGoodRow R255E15Model2Bits, noGoodRow R255E15Model3Bits, noGoodRow R255E15Model4Bits, noGoodRow R255E15Model5Bits, noGoodRow R255E15Model6Bits, noGoodRow R255E15Model7Bits, noGoodRow R255E15Model8Bits, noGoodRow R255E15Model9Bits, noGoodRow R255E15Model10Bits, noGoodRow R255E15Model11Bits, noGoodRow R255E15Model12Bits, noGoodRow R255E15Model13Bits, noGoodRow R255E15Model14Bits, noGoodRow R255E15Model15Bits, noGoodRow R255E15Model16Bits, noGoodRow R255E15Model17Bits, noGoodRow R255E15Model18Bits, noGoodRow R255E15Model19Bits, noGoodRow R255E15Model20Bits, noGoodRow R255E15Model21Bits, noGoodRow R255E15Model22Bits, noGoodRow R255E15Model23Bits, noGoodRow R255E15Model24Bits, noGoodRow R255E15Model25Bits, noGoodRow R255E15Model26Bits, noGoodRow R255E15Model27Bits, noGoodRow R255E15Model28Bits, noGoodRow R255E15Model29Bits, noGoodRow R255E15Model30Bits, noGoodRow R255E15Model31Bits, noGoodRow R255E15Model32Bits, noGoodRow R255E15Model33Bits, noGoodRow R255E15Model34Bits, noGoodRow R255E15Model35Bits, noGoodRow R255E15Model36Bits, noGoodRow R255E15Model37Bits, noGoodRow R255E15Model38Bits, noGoodRow R255E15Model39Bits, noGoodRow R255E15Model40Bits, noGoodRow R255E15Model41Bits, noGoodRow R255E15Model42Bits, noGoodRow R255E15Model43Bits, noGoodRow R255E15Model44Bits, noGoodRow R255E15Model45Bits, noGoodRow R255E15Model46Bits, noGoodRow R255E15Model47Bits, noGoodRow R255E15Model48Bits, noGoodRow R255E15Model49Bits, noGoodRow R255E15Model50Bits, noGoodRow R255E15Model51Bits, noGoodRow R255E15Model52Bits, noGoodRow R255E15Model53Bits, noGoodRow R255E15Model54Bits, noGoodRow R255E15Model55Bits, noGoodRow R255E15Model56Bits, noGoodRow R255E15Model57Bits, noGoodRow R255E15Model58Bits, noGoodRow R255E15Model59Bits, noGoodRow R255E15Model60Bits, noGoodRow R255E15Model61Bits, noGoodRow R255E15Model62Bits, noGoodRow R255E15Model63Bits, noGoodRow R255E15Model64Bits, noGoodRow R255E15Model65Bits, noGoodRow R255E15Model66Bits, noGoodRow R255E15Model67Bits, noGoodRow R255E15Model68Bits, noGoodRow R255E15Model69Bits, noGoodRow R255E15Model70Bits, noGoodRow R255E15Model71Bits, noGoodRow R255E15Model72Bits, noGoodRow R255E15Model73Bits, noGoodRow R255E15Model74Bits, noGoodRow R255E15Model75Bits, noGoodRow R255E15Model76Bits, noGoodRow R255E15Model77Bits, noGoodRow R255E15Model78Bits, noGoodRow R255E15Model79Bits, noGoodRow R255E15Model80Bits, noGoodRow R255E15Model81Bits, noGoodRow R255E15Model82Bits, noGoodRow R255E15Model83Bits] := by rfl
  have hcutrow : ∀ r ∈ n41ConditionalR255E15Cuts, r.Satisfies (erdos1011LPValuation 10 5 (erdos1011LPGraphEdge 5 K) F) := by
    intro r hr
    rw [hcuts] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> subst r
    · exact R255E15Model0_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model1_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model2_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model3_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model4_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model5_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model6_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model7_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model8_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model9_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model10_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model11_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model12_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model13_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model14_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model15_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model16_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model17_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model18_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model19_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model20_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model21_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model22_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model23_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model24_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model25_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model26_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model27_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model28_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model29_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model30_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model31_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model32_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model33_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model34_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model35_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model36_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model37_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model38_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model39_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model40_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model41_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model42_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model43_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model44_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model45_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model46_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model47_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model48_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model49_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model50_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model51_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model52_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model53_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model54_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model55_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model56_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model57_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model58_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model59_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model60_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model61_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model62_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model63_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model64_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model65_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model66_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model67_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model68_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model69_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model70_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model71_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model72_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model73_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model74_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model75_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model76_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model77_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model78_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model79_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model80_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model81_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model82_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
    · exact R255E15Model83_cut hcyc hA hB hPA hDC hRmask hJmask hdom hmin hR hcov hnon hprice hcontra hcaps hcovA hcovB hrichA hrichB
  apply erdos1011_lp_n41_cond_s10a6l5star_R255J229t2_infeasible (erdos1011LPValuation 10 5 (erdos1011LPGraphEdge 5 K) F) ?_ erdos1011_lpValuation_bounds ?_
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).1
    · exact hcutrow r hr
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hrows r hr).2 p hp
    · have hh : ∀ r ∈ n41ConditionalR255E15Cuts, ∀ p ∈ r.coeffs, p.1 < 4096 := by decide +kernel
      exact hh r hr p hp

#print axioms R255E15_actual_closure
end ProofLab.Erdos1011N41
