import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011FamilyRelabelTight
import ProofLab.Erdos1011LPGraphJunction
import ProofLab.Erdos1011PriceS10A6L5StarCover
import ProofLab.Erdos1011LPExterior
import ProofLab.Erdos1011PriceS10A6L5StarTypeBound
import ProofLab.Erdos1011SparseS10A6L5StarKeyR63J37T2R63J37T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR63J37T3R63J37T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J37T2R127J37T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J97T2R127J97T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR125J101T2R125J101T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR125J101T3R125J101T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR125J101T4R125J101T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T4R127J101T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T6R127J101T6Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T7R127J101T7Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T8R127J101T8Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T9R127J101T9Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J101T2R239J101T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J101T3R239J101T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J101T4R239J101T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T2R253J101T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T3R253J101T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T4R253J101T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T5R253J101T5Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J101T6R253J101T6Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J225T2R239J225T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J225T3R239J225T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J101T2R255J101T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J101T3R255J101T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J225T2R255J225T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J225T3R255J225T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR239J229T2R239J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T2R253J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T3R253J229T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T4R253J229T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T5R253J229T5Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR253J229T6R253J229T6Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T2R255J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T3R255J229T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T4R255J229T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T5R255J229T5Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T6R255J229T6Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T7R255J229T7Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR255J229T8R255J229T8Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR495J229T2R495J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T2R509J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T3R509J229T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR509J229T4R509J229T4Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR511J229T2R511J229T2Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR511J229T3R511J229T3Assembly
import ProofLab.Erdos1011SparseS10A6L5StarKeyR1023J485T1R1023J485T1Assembly

def erdos1011OrdinaryS10A6L5StarClosed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011_s10a6l5star_type_dispatch (p : Nat × Nat × Nat)
    (h : p ∈ erdos1011PriceS10A6L5StarTypeBoundTypes) :
    erdos1011OrdinaryS10A6L5StarClosed p.1 p.2.1 p.2.2 := by
  simp only [erdos1011PriceS10A6L5StarTypeBoundTypes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011_lp_s10a6l5star_R63J37t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R63J37t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J37t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J97t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R125J101t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R125J101t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R125J101t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t5_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t6_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t7_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t8_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R127J101t9_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J101t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J101t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J101t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J101t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J101t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J101t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J101t5_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J101t6_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J225t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J225t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J101t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J101t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J225t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J225t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R239J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J229t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J229t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J229t5_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R253J229t6_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t5_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t6_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t7_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R255J229t8_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R495J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R509J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R509J229t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R509J229t4_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R511J229t2_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R511J229t3_infeasible
  · subst p
    exact erdos1011_lp_s10a6l5star_R1023J485t1_infeasible

set_option maxRecDepth 8192 in
theorem erdos1011_s10a6l5star_graph_case
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 10))}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hcap : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6)
    (hedge : K.edgeFinset.card ≤ 19)
    (hext : Erdos1011ExteriorNoMatching 5 K)
    (hA : A ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 73 := by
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
  have hw := erdos1011_weight16_eq_card_decode_10
  have hpart : (erdos1011LPAllOrderedPairs 10).Perm
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 10 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hpart
  have hedge' : ((erdos1011CandPairs 10 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (19 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 73) (hPA.trans hA) hprice hsurp htle hw
    (by omega) (by rwa [he])
  have hnum : ∀ a b : Nat, 2 * (73 : Int) + 2 * t ≤
        (erdos1011Row (erdos1011CapUniverse 10 5 6) (erdos1011Encode 10 R) (erdos1011Encode 10 J) a b : Int) + 2 * 19 :=
    fun a b => erdos1011_lp_price_bound hedge' (hprice' a b)
  have hRlt := erdos1011_encode_lt 10 R
  have hJlt := erdos1011_encode_lt 10 J
  have hJmem : erdos1011Encode 10 J ∈ erdos1011CapUniverse 10 5 6 :=
    (List.mem_filter.mp (erdos1011_lp_encode_actual_of_mem (hB hJB))).1
  have hsub : erdos1011Encode 10 J &&& erdos1011Encode 10 R = erdos1011Encode 10 J := by
    apply (erdos1011_decode_subset_iff hJlt hRlt).mp
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceS10A6L5Star (by omega) hJmem hsub
  have hbad : (erdos1011Encode 10 R,erdos1011Encode 10 J) ∈ erdos1011PriceS10A6L5StarBad := by
    rcases hcase with hg | hb
    · exfalso
      have h := hnum a b
      unfold erdos1011PriceS10A6L5StarLimit at hg
      by_cases hRfull : erdos1011Encode 10 R = 1023
      · rw [if_pos hRfull] at hg
        have hRu : R = Finset.univ := (erdos1011_encode_full_iff R).mp hRfull
        have ht : t = 1 := by simp [t,hRu]
        omega
      · rw [if_neg hRfull] at hg
        have ht := ht2 (fun h => hRfull ((erdos1011_encode_full_iff R).mpr h))
        omega
    · exact hb
  obtain ⟨q,hq,π,hπ,hπinv,hqR,hqJ⟩ := erdos1011PriceS10A6L5StarBadWitness _ hbad
  let K' := K.comap π.symm
  let A' := erdos1011RelabelFamily π A
  let B' := erdos1011RelabelFamily π B
  let P' := erdos1011RelabelFamily π P
  let R' := R.map π.toEmbedding
  let J' := J.map π.toEmbedding
  have hrq : erdos1011Encode 10 R' = q.1 := by
    rw [← erdos1011_relabel_encode]
    exact hqR
  have hjq : erdos1011Encode 10 J' = q.2 := by
    rw [← erdos1011_relabel_encode]
    exact hqJ
  have hUperm := erdos1011_capUniverse_relabel_perm (alpha := 6) π (by decide : 5 ≤ 10) hπ hπinv hw
  have hnumq : ∀ a b : Nat, a < 11 → b < 21 → 2 * (73 : Int) + 2 * t ≤
      (erdos1011Row (erdos1011CapUniverse 10 5 6) q.1 q.2 a b : Int) + 2 * 19 := by
    intro a b _ _
    rw [← hqR,← hqJ,erdos1011_relabel_row_same_universe π _ a b hRlt hJlt
      (fun i hi => (erdos1011_mem_capUniverse hi).1) hw hUperm]
    exact hnum a b
  have hqt : if q.1 = 1023 then t = 1 else 2 ≤ t := by
    have hfull : q.1 = 1023 ↔ R = Finset.univ := by
      rw [← hrq]
      exact (erdos1011_encode_full_iff R').trans (erdos1011_relabel_map_univ_iff π R)
    by_cases hqfull : q.1 = 1023
    · simp [hqfull,t,hfull.mp hqfull]
    · simp [hqfull,ht2 (fun h => hqfull (hfull.mpr h))]
  have htype := erdos1011PriceS10A6L5StarTypeBoundType q t hq hqt hnumq
  have hdisp := erdos1011_s10a6l5star_type_dispatch (q.1,q.2,t) htype
  have htri' := erdos1011_relabel_graph_triangleFree π htri
  have hcyc' := erdos1011_relabel_cycleGraph π (by decide : 5 ≤ 10) (by decide : 2 ≤ 5) hπ hcyc
  have hcap' := erdos1011_relabel_cap π hcap
  have heq := erdos1011_relabel_graph_edge_card π K
  have hedge'₂ : K'.edgeFinset.card ≤ 19 := by change (K.comap π.symm).edgeFinset.card ≤ 19; rwa [heq]
  have heallow' : K'.edgeFinset.card ≤ 73 := by omega
  have hc' : 73 < K'.edgeFinset.card + Erdos1011.supportSurplus A' B' := by
    change 73 < (K.comap π.symm).edgeFinset.card + Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B)
    rwa [heq,erdos1011_relabel_supportSurplus]
  have hUeq := erdos1011_lp_actual_family_relabel (alpha := 6) π (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hπ hcyc hw
  have hA' : A' ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K')).toFinset := by
    rw [← hUeq]
    exact (erdos1011_relabel_family_subset π).mpr hA
  have hB' : B' ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 6 (erdos1011LPGraphEdge 5 K')).toFinset := by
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
  have hJ' := ((erdos1011_lp_actual_family_iff (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc' hw).mp (hB' hJB')).2.1
  have hnon' := erdos1011_relabel_nontight π hnon
  have hcovA' := erdos1011_relabel_coverage π hcovA
  have hcovB' := erdos1011_relabel_coverage π hcovB
  have hrichA' := erdos1011_relabel_rich π hrichA
  have hrichB' := erdos1011_relabel_rich π hrichB
  have hextp := erdos1011_exterior_noMatching_relabel π (by decide : 5 ≤ 10) hπinv hext
  apply erdos1011_lp_graph_junction (ext := 2) (t := t) (by decide) (by decide) (by decide)
    htri' hcyc' hw hcap' hpart hedge'₂ heallow' hc' (by omega) (fun _ => erdos1011_exterior_noMatching_rows hextp)
    hB' (hPA'.trans hA') hprice'₂ hsurp' htle' htcover' hJ' hnon' hcovB' hrichB'
  rw [hrq,hjq]
  exact hdisp

#print axioms erdos1011_s10a6l5star_graph_case

#print axioms erdos1011_s10a6l5star_type_dispatch
