import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011FamilyRelabelTight
import ProofLab.Erdos1011LPGraphJunction
import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011PriceN41S9A5L5Cover
import ProofLab.Erdos1011PriceN41S9A5L5TypeBound
import ProofLab.Erdos1011N41S9L5ActualClosure
import ProofLab.Erdos1011N41S9A5L5R61J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R63J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R63J37T3Assembly
import ProofLab.Erdos1011N41S9A5L5R63J37T4Assembly
import ProofLab.Erdos1011N41S9A5L5R63J37T5Assembly
import ProofLab.Erdos1011N41S9A5L5R63J37T6Assembly
import ProofLab.Erdos1011N41S9A5L5R111J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R111J37T3Assembly
import ProofLab.Erdos1011N41S9A5L5R111J37T4Assembly
import ProofLab.Erdos1011N41S9A5L5R125J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R125J37T3Assembly
import ProofLab.Erdos1011N41S9A5L5R125J37T4Assembly
import ProofLab.Erdos1011N41S9A5L5R237J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R111J97T2Assembly
import ProofLab.Erdos1011N41S9A5L5R111J97T3Assembly
import ProofLab.Erdos1011N41S9A5L5R111J97T4Assembly
import ProofLab.Erdos1011N41S9A5L5R127J37T2Assembly
import ProofLab.Erdos1011N41S9A5L5R127J97T2Assembly
import ProofLab.Erdos1011N41S9A5L5R111J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R111J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R125J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R125J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R125J101T4Assembly
import ProofLab.Erdos1011N41ReplayS9L5A5E16X0R125J101T5
import ProofLab.Erdos1011N41S9A5L5R125J101T6Assembly
import ProofLab.Erdos1011N41S9A5L5R125J101T7Assembly
import ProofLab.Erdos1011N41S9A5L5R237J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T4Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T5Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T6Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T7Assembly
import ProofLab.Erdos1011N41S9A5L5R127J101T8Assembly
import ProofLab.Erdos1011N41S9A5L5R239J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R239J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R253J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R253J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R253J101T4Assembly
import ProofLab.Erdos1011N41S9A5L5R253J101T5Assembly
import ProofLab.Erdos1011N41S9A5L5R255J101T2Assembly
import ProofLab.Erdos1011N41S9A5L5R255J101T3Assembly
import ProofLab.Erdos1011N41S9A5L5R255J101T4Assembly
import ProofLab.Erdos1011N41S9A5L5R239J229T2Assembly
import ProofLab.Erdos1011N41S9A5L5R253J229T2Assembly
import ProofLab.Erdos1011N41S9A5L5R255J229T2Assembly
import ProofLab.Erdos1011N41S9A5L5R255J229T3Assembly
import ProofLab.Erdos1011N41S9A5L5R255J229T4Assembly
import ProofLab.Erdos1011N41S9A5L5R255J229T5Assembly
import ProofLab.Erdos1011N41S9A5L5R509J229T2Assembly
namespace ProofLab.Erdos1011N41

def erdos1011OrdinaryN41S9A5L5Closed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s9a5l5_context_dispatch (p : Nat × Nat × Nat)
    (h : p ∈ erdos1011PriceN41S9A5L5TypeBoundTypes) :
    erdos1011OrdinaryN41S9A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (511,229,1) := by
  simp only [erdos1011PriceN41S9A5L5TypeBoundTypes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R61J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R63J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R63J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R63J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R63J37t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R63J37t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R237J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J97t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J97t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J97t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J97t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R111J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s9l5a5e16x0_R125J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R125J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R237J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R127J101t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R239J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R239J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R253J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R253J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R253J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R253J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R239J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R253J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R255J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s9a5l5_R509J229t2_infeasible
  · subst p
    exact Or.inr (rfl)

set_option maxRecDepth 8192 in
theorem erdos1011_n41_s9a5l5_graph_case_actual
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 9))}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 9 5 ≤ K)
    (hcap : ∀ I : Finset (Fin 9), K.IsIndepSet (I : Set (Fin 9)) → I.card ≤ 5)
    (hedge : K.edgeFinset.card ≤ 16)
    (hA : A ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 9
      (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcaps : K.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A B ≤ 41 → ((erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15))
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 55 := by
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
  have hw := erdos1011_weight16_eq_card_decode_9
  have hpart : (erdos1011LPAllOrderedPairs 9).Perm
      (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 9 5) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hcyc hpart
  have hedge' : ((erdos1011CandPairs 9 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) : Int) ≤ (16 : Int)-5 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 55) (hPA.trans hA) hprice hsurp htle hw
    (by omega) (by rwa [he])
  have hnum : ∀ a b : Nat, 2 * (55 : Int) + 2 * t ≤
        (erdos1011Row (erdos1011CapUniverse 9 5 5) (erdos1011Encode 9 R) (erdos1011Encode 9 J) a b : Int) + 2 * 16 :=
    fun a b => erdos1011_lp_price_bound hedge' (hprice' a b)
  have hRlt := erdos1011_encode_lt 9 R
  have hJlt := erdos1011_encode_lt 9 J
  have hJmem : erdos1011Encode 9 J ∈ erdos1011CapUniverse 9 5 5 :=
    (List.mem_filter.mp (erdos1011_lp_encode_actual_of_mem (hB hJB))).1
  have hsub : erdos1011Encode 9 J &&& erdos1011Encode 9 R = erdos1011Encode 9 J := by
    apply (erdos1011_decode_subset_iff hJlt hRlt).mp
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceN41S9A5L5 (by omega) hJmem hsub
  have hbad : (erdos1011Encode 9 R,erdos1011Encode 9 J) ∈ erdos1011PriceN41S9A5L5Bad := by
    rcases hcase with hg | hb
    · exfalso
      have h := hnum a b
      unfold erdos1011PriceN41S9A5L5Limit at hg
      by_cases hRfull : erdos1011Encode 9 R = 511
      · rw [if_pos hRfull] at hg
        have hRu : R = Finset.univ := (erdos1011_encode_full_iff R).mp hRfull
        have ht : t = 1 := by simp [t,hRu]
        omega
      · rw [if_neg hRfull] at hg
        have ht := ht2 (fun h => hRfull ((erdos1011_encode_full_iff R).mpr h))
        omega
    · exact hb
  obtain ⟨q,hq,π,hπ,hπinv,hqR,hqJ⟩ := erdos1011PriceN41S9A5L5BadWitness _ hbad
  let K' := K.comap π.symm
  let A' := erdos1011RelabelFamily π A
  let B' := erdos1011RelabelFamily π B
  let P' := erdos1011RelabelFamily π P
  let R' := R.map π.toEmbedding
  let J' := J.map π.toEmbedding
  have hrq : erdos1011Encode 9 R' = q.1 := by
    rw [← erdos1011_relabel_encode]
    exact hqR
  have hjq : erdos1011Encode 9 J' = q.2 := by
    rw [← erdos1011_relabel_encode]
    exact hqJ
  have hUperm := erdos1011_capUniverse_relabel_perm (alpha := 5) π (by decide : 5 ≤ 9) hπ hπinv hw
  have hnumq : ∀ a b : Nat, a < 11 → b < 21 → 2 * (55 : Int) + 2 * t ≤
      (erdos1011Row (erdos1011CapUniverse 9 5 5) q.1 q.2 a b : Int) + 2 * 16 := by
    intro a b _ _
    rw [← hqR,← hqJ,erdos1011_relabel_row_same_universe π _ a b hRlt hJlt
      (fun i hi => (erdos1011_mem_capUniverse hi).1) hw hUperm]
    exact hnum a b
  have hqt : if q.1 = 511 then t = 1 else 2 ≤ t := by
    have hfull : q.1 = 511 ↔ R = Finset.univ := by
      rw [← hrq]
      exact (erdos1011_encode_full_iff R').trans (erdos1011_relabel_map_univ_iff π R)
    by_cases hqfull : q.1 = 511
    · simp [hqfull,t,hfull.mp hqfull]
    · simp [hqfull,ht2 (fun h => hqfull (hfull.mpr h))]
  have htype := erdos1011PriceN41S9A5L5TypeBoundType q t hq hqt hnumq
  have hdisp := erdos1011_n41_s9a5l5_context_dispatch (q.1,q.2,t) htype
  have htri' := erdos1011_relabel_graph_triangleFree π htri
  have hcyc' := erdos1011_relabel_cycleGraph π (by decide : 5 ≤ 9) (by decide : 2 ≤ 5) hπ hcyc
  have hcap' := erdos1011_relabel_cap π hcap
  have heq := erdos1011_relabel_graph_edge_card π K
  have hedge'₂ : K'.edgeFinset.card ≤ 16 := by change (K.comap π.symm).edgeFinset.card ≤ 16; rwa [heq]
  have heallow' : K'.edgeFinset.card ≤ 55 := by omega
  have hc' : 55 < K'.edgeFinset.card + Erdos1011.supportSurplus A' B' := by
    change 55 < (K.comap π.symm).edgeFinset.card + Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B)
    rwa [heq,erdos1011_relabel_supportSurplus]
  have hUeq := erdos1011_lp_actual_family_relabel (alpha := 5) π (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hπ hcyc hw
  have hA' : A' ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K')).toFinset := by
    rw [← hUeq]
    exact (erdos1011_relabel_family_subset π).mpr hA
  have hB' : B' ⊆ erdos1011DecodeFamily 9 (erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K')).toFinset := by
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
  have hJ' := ((erdos1011_lp_actual_family_iff (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hcyc' hw).mp (hB' hJB')).2.1
  have hnon' := erdos1011_relabel_nontight π hnon
  have hcovA' := erdos1011_relabel_coverage π hcovA
  have hcovB' := erdos1011_relabel_coverage π hcovB
  have hrichA' := erdos1011_relabel_rich π hrichA
  have hrichB' := erdos1011_relabel_rich π hrichB
  have hcaps' : K'.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A' B' ≤ 41 → ((erdos1011EncodeFamily 9 A').card ≤ 15 ∧ (erdos1011EncodeFamily 9 B').card ≤ 15) := by
    change (K.comap π.symm).edgeFinset.card ≤ 15 → Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) ≤ 41 → ((erdos1011EncodeFamily 9 (erdos1011RelabelFamily π A)).card ≤ 15 ∧ (erdos1011EncodeFamily 9 (erdos1011RelabelFamily π B)).card ≤ 15)
    simpa only [erdos1011_relabel_graph_edge_card,erdos1011_relabel_supportSurplus,structured_relabel_encode_card] using hcaps
  have hdom' := erdos1011_relabel_dom π hdom
  have hmin' := erdos1011_relabel_minimal π hmin
  have hcovR' := erdos1011_relabel_tight_cover π hcovR
  have hDC' := erdos1011_relabel_degreeCompatible π hcompat
  have hR' : R' = Erdos1011.supportTightUnion P' B' := by
    change R.map π.toEmbedding = Erdos1011.supportTightUnion (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B)
    rw [hR]
    exact structured_relabel_tight_union π P B
  rcases hdisp with hOrd | hSpec
  · apply erdos1011_lp_graph_junction (ext := 0) (t := t) (by decide) (by decide) (by decide)
      htri' hcyc' hw hcap' hpart hedge'₂ heallow' hc' (by omega) (by omega)
      hB' (hPA'.trans hA') hprice'₂ hsurp' htle' htcover' hJ' hnon' hcovB' hrichB'
    rw [hrq,hjq]
    exact hOrd
  · have hrr : erdos1011Encode 9 R' = 511 := hrq.trans (congrArg Prod.fst hSpec)
    have hjj : erdos1011Encode 9 J' = 229 := hjq.trans (congrArg (fun p : Nat × Nat × Nat => p.2.1) hSpec)
    exact S9L5_actual_closure htri' hcap' hedge'₂ hcyc' hA' hB' hPA' hDC' hrr hjj hdom' hmin' hR' hcovR' hnon' hprice'₂ hsurp' hJ' hc' hcaps' hcovA' hcovB' hrichA' hrichB'

#print axioms erdos1011_n41_s9a5l5_graph_case_actual
end ProofLab.Erdos1011N41
