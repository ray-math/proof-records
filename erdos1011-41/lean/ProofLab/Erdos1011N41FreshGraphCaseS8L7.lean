import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011FamilyRelabelTight
import ProofLab.Erdos1011S8EqGraphJunction
import ProofLab.Erdos1011PriceN41FreshS8L7Cover
import ProofLab.Erdos1011PriceN41FreshS8L7TypeBound
import ProofLab.Erdos1011N41S8L7R31J21T2Assembly
import ProofLab.Erdos1011N41S8L7R55J21T2Assembly
import ProofLab.Erdos1011N41S8L7R55J21T3Assembly
import ProofLab.Erdos1011N41S8L7R87J21T2Assembly
import ProofLab.Erdos1011N41S8L7R87J21T3Assembly
import ProofLab.Erdos1011N41S8L7R87J21T4Assembly
import ProofLab.Erdos1011N41S8L7R117J21T2Assembly
import ProofLab.Erdos1011N41S8L7R117J21T3Assembly
import ProofLab.Erdos1011N41S8L7R117J21T4Assembly
import ProofLab.Erdos1011N41S8L7R63J21T2Assembly
import ProofLab.Erdos1011N41S8L7R63J21T3Assembly
import ProofLab.Erdos1011N41S8L7R63J21T4Assembly
import ProofLab.Erdos1011N41S8L7R63J21T5Assembly
import ProofLab.Erdos1011N41S8L7R119J21T2Assembly
import ProofLab.Erdos1011N41S8L7R119J21T3Assembly
import ProofLab.Erdos1011N41S8L7R119J21T4Assembly
import ProofLab.Erdos1011N41S8L7R119J21T5Assembly
import ProofLab.Erdos1011N41S8L7R183J21T2Assembly
import ProofLab.Erdos1011N41S8L7R215J21T2Assembly
import ProofLab.Erdos1011N41S8L7R215J21T3Assembly
import ProofLab.Erdos1011N41S8L7R245J21T2Assembly
import ProofLab.Erdos1011N41S8L7R189J133T2Assembly
import ProofLab.Erdos1011N41S8L7R127J21T2Assembly
import ProofLab.Erdos1011N41S8L7R127J21T3Assembly
import ProofLab.Erdos1011N41S8L7R127J21T4Assembly
import ProofLab.Erdos1011N41S8L7R191J21T2Assembly
import ProofLab.Erdos1011N41S8L7R253J133T2Assembly
import ProofLab.Erdos1011N41S8L7R159J149T2Assembly
import ProofLab.Erdos1011N41S8L7R159J149T3Assembly
import ProofLab.Erdos1011N41S8L7R183J149T2Assembly
import ProofLab.Erdos1011N41S8L7R215J149T2Assembly
import ProofLab.Erdos1011N41S8L7R215J149T3Assembly
import ProofLab.Erdos1011N41S8L7R245J149T2Assembly
import ProofLab.Erdos1011N41S8L7R245J149T3Assembly
import ProofLab.Erdos1011N41S8L7R191J149T2Assembly
import ProofLab.Erdos1011N41S8L7R191J149T3Assembly
import ProofLab.Erdos1011S8EqN41l7r247j149t2TreeAssembly
import ProofLab.Erdos1011S8EqN41l7r247j149t3TreeAssembly
import ProofLab.Erdos1011N41S8L7R247J149T4Assembly
import ProofLab.Erdos1011S8EqN41l7r255j149t1TreeAssembly

namespace ProofLab.Erdos1011N41

def erdos1011OrdinaryN41FreshS8L7Closed (R J t : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 R J t,r.Satisfies x) →
    (∀ j,j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
    (∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 R J t, ∀ p ∈ r.coeffs,p.1 < 4096) → False

def erdos1011SpecialN41FreshS8L7Closed (R J t W smax : Nat) : Prop :=
  ∀ x : Nat → Int,
    (∀ r ∈ erdos1011S8EqRows 7 4 39 13 R J t W smax,r.Satisfies x) →
    (∀ j,j < 3428 → 0 ≤ x j ∧ x j ≤ (if 2916 ≤ j ∧ j < 3172 then (smax : Int) else 1)) →
    (∀ r ∈ erdos1011S8EqRows 7 4 39 13 R J t W smax, ∀ p ∈ r.coeffs,p.1 < 4096) → False

theorem erdos1011_n41_s8l7_type_dispatch (p : Nat × Nat × Nat)
    (h : p ∈ erdos1011PriceN41FreshS8L7TypeBoundTypes) :
    erdos1011OrdinaryN41FreshS8L7Closed p.1 p.2.1 p.2.2 ∨
      (p = (247,149,2) ∧ erdos1011SpecialN41FreshS8L7Closed p.1 p.2.1 p.2.2 30 3) ∨
      (p = (247,149,3) ∧ erdos1011SpecialN41FreshS8L7Closed p.1 p.2.1 p.2.2 30 3) ∨
      (p = (255,149,1) ∧ erdos1011SpecialN41FreshS8L7Closed p.1 p.2.1 p.2.2 29 2) := by
  simp only [erdos1011PriceN41FreshS8L7TypeBoundTypes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R31J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R55J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R55J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R87J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R87J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R87J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R117J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R117J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R117J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R63J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R63J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R63J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R63J21t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R119J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R119J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R119J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R119J21t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R183J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R215J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R215J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R245J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R189J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R127J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R127J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R127J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R191J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R253J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R159J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R159J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R183J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R215J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R215J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R245J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R245J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R191J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R191J149t3_infeasible
  · subst p
    exact Or.inr (Or.inl ⟨rfl,erdos1011S8EqN41l7r247j149t2_infeasible⟩)
  · subst p
    exact Or.inr (Or.inr (Or.inl ⟨rfl,erdos1011S8EqN41l7r247j149t3_infeasible⟩))
  · subst p
    exact Or.inl erdos1011_lp_n41_s8l7_R247J149t4_infeasible
  · subst p
    exact Or.inr (Or.inr (Or.inr (⟨rfl,erdos1011S8EqN41l7r255j149t1_infeasible⟩)))

theorem erdos1011_n41_s8l7_graph_case
    {K : SimpleGraph (Fin 8)} [DecidableRel K.Adj]
    {A B : Finset (Finset (Fin 8))}
    (htri : K.CliqueFree 3) (hcyc : Erdos1011.cycleGraph 8 7 ≤ K)
    (hcap : ∀ I : Finset (Fin 8), K.IsIndepSet (I : Set (Fin 8)) → I.card ≤ 4)
    (hedge : K.edgeFinset.card ≤ 13)
    (hA : A ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 7 4 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 8
      (erdos1011LPActualUniverse 8 7 4 (erdos1011LPGraphEdge 7 K)).toFinset)
    (hcompat : Erdos1011.DegreeCompatible A B)
    (hcovA : ∀ v : Fin 8, ∃ I ∈ A, v ∈ I)
    (hcovB : ∀ v : Fin 8, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 8 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) →
      ∃ I ∈ B, Erdos1011Rainbow c I) :
    K.edgeFinset.card + Erdos1011.supportSurplus A B ≤ 39 := by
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
  have hw := erdos1011_weight16_eq_card_decode_8
  have hpart : (erdos1011LPAllOrderedPairs 8).Perm
      (erdos1011LPCycleOrderedPairs 7 ++ erdos1011LPNonCloseCand 8 7) := by decide +kernel
  have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 7) (by decide : 7 ≤ 8) hcyc hpart
  have hedge' : ((erdos1011CandPairs 8 7).countP (fun e => erdos1011LPGraphEdge 7 K e.1 e.2) : Int) ≤ (13 : Int)-7 := by omega
  have hprice' := erdos1011_lp_price_of_selected_package (allow := 39) (hPA.trans hA) hprice hsurp htle hw
    (by omega) (by rwa [he])
  have hnum : ∀ a b : Nat, 2 * (39 : Int) + 2 * t ≤
        (erdos1011Row (erdos1011CapUniverse 8 7 4) (erdos1011Encode 8 R) (erdos1011Encode 8 J) a b : Int) + 2 * 13 :=
    fun a b => erdos1011_lp_price_bound hedge' (hprice' a b)
  have hRlt := erdos1011_encode_lt 8 R
  have hJlt := erdos1011_encode_lt 8 J
  have hJmem : erdos1011Encode 8 J ∈ erdos1011CapUniverse 8 7 4 :=
    (List.mem_filter.mp (erdos1011_lp_encode_actual_of_mem (hB hJB))).1
  have hsub : erdos1011Encode 8 J &&& erdos1011Encode 8 R = erdos1011Encode 8 J := by
    apply (erdos1011_decode_subset_iff hJlt hRlt).mp
    rwa [erdos1011_decode_encode,erdos1011_decode_encode]
  obtain ⟨a,b,bound,ha,hb,hrow,hcase⟩ := erdos1011PriceN41FreshS8L7 (by omega) hJmem hsub
  have hbad : (erdos1011Encode 8 R,erdos1011Encode 8 J) ∈ erdos1011PriceN41FreshS8L7Bad := by
    rcases hcase with hg | hb
    · exfalso
      have h := hnum a b
      unfold erdos1011PriceN41FreshS8L7Limit at hg
      by_cases hRfull : erdos1011Encode 8 R = 255
      · rw [if_pos hRfull] at hg
        have hRu : R = Finset.univ := (erdos1011_encode_full_iff R).mp hRfull
        have ht : t = 1 := by simp [t,hRu]
        omega
      · rw [if_neg hRfull] at hg
        have ht := ht2 (fun h => hRfull ((erdos1011_encode_full_iff R).mpr h))
        omega
    · exact hb
  obtain ⟨q,hq,π,hπ,hπinv,hqR,hqJ⟩ := erdos1011PriceN41FreshS8L7BadWitness _ hbad
  let K' := K.comap π.symm
  let A' := erdos1011RelabelFamily π A
  let B' := erdos1011RelabelFamily π B
  let P' := erdos1011RelabelFamily π P
  let R' := R.map π.toEmbedding
  let J' := J.map π.toEmbedding
  have hrq : erdos1011Encode 8 R' = q.1 := by
    rw [← erdos1011_relabel_encode]
    exact hqR
  have hjq : erdos1011Encode 8 J' = q.2 := by
    rw [← erdos1011_relabel_encode]
    exact hqJ
  have hUperm := erdos1011_capUniverse_relabel_perm (alpha := 4) π (by decide : 7 ≤ 8) hπ hπinv hw
  have hnumq : ∀ a b : Nat, a < 11 → b < 21 → 2 * (39 : Int) + 2 * t ≤
      (erdos1011Row (erdos1011CapUniverse 8 7 4) q.1 q.2 a b : Int) + 2 * 13 := by
    intro a b _ _
    rw [← hqR,← hqJ,erdos1011_relabel_row_same_universe π _ a b hRlt hJlt
      (fun i hi => (erdos1011_mem_capUniverse hi).1) hw hUperm]
    exact hnum a b
  have hqt : if q.1 = 255 then t = 1 else 2 ≤ t := by
    have hfull : q.1 = 255 ↔ R = Finset.univ := by
      rw [← hrq]
      exact (erdos1011_encode_full_iff R').trans (erdos1011_relabel_map_univ_iff π R)
    by_cases hqfull : q.1 = 255
    · simp [hqfull,t,hfull.mp hqfull]
    · simp [hqfull,ht2 (fun h => hqfull (hfull.mpr h))]
  have htype := erdos1011PriceN41FreshS8L7TypeBoundType q t hq hqt hnumq
  have hdisp := erdos1011_n41_s8l7_type_dispatch (q.1,q.2,t) htype
  have htri' := erdos1011_relabel_graph_triangleFree π htri
  have hcyc' := erdos1011_relabel_cycleGraph π (by decide : 7 ≤ 8) (by decide : 2 ≤ 7) hπ hcyc
  have hcap' := erdos1011_relabel_cap π hcap
  have heq := erdos1011_relabel_graph_edge_card π K
  have hedge'₂ : K'.edgeFinset.card ≤ 13 := by change (K.comap π.symm).edgeFinset.card ≤ 13; rwa [heq]
  have heallow' : K'.edgeFinset.card ≤ 39 := by omega
  have hc' : 39 < K'.edgeFinset.card + Erdos1011.supportSurplus A' B' := by
    change 39 < (K.comap π.symm).edgeFinset.card + Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B)
    rwa [heq,erdos1011_relabel_supportSurplus]
  have hUeq := erdos1011_lp_actual_family_relabel (alpha := 4) π (by decide : 2 ≤ 7) (by decide : 7 ≤ 8) hπ hcyc hw
  have hA' : A' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 7 4 (erdos1011LPGraphEdge 7 K')).toFinset := by
    rw [← hUeq]
    exact (erdos1011_relabel_family_subset π).mpr hA
  have hB' : B' ⊆ erdos1011DecodeFamily 8 (erdos1011LPActualUniverse 8 7 4 (erdos1011LPGraphEdge 7 K')).toFinset := by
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
  have hJ' := ((erdos1011_lp_actual_family_iff (by decide : 2 ≤ 7) (by decide : 7 ≤ 8) hcyc' hw).mp (hB' hJB')).2.1
  have hnon' := erdos1011_relabel_nontight π hnon
  have hcovA' := erdos1011_relabel_coverage π hcovA
  have hcovB' := erdos1011_relabel_coverage π hcovB
  have hrichA' := erdos1011_relabel_rich π hrichA
  have hrichB' := erdos1011_relabel_rich π hrichB
  rcases hdisp with ho | hs | hs | hs
  · apply erdos1011_lp_graph_junction (ext := 0) (t := t) (by decide) (by decide) (by decide)
      htri' hcyc' hw hcap' hpart hedge'₂ heallow' hc' (by omega) (by omega)
      hB' (hPA'.trans hA') hprice'₂ hsurp' htle' htcover' hJ' hnon' hcovB' hrichB'
    rw [hrq,hjq]
    exact ho
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 247 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 149 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 2 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 7 4) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 30 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,6,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 30) (smax := 3)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 247 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 149 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 3 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 7 4) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 30 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,6,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 30) (smax := 3)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2
  · have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcovR
    have hsing' := erdos1011_relabel_singleton_capacity π hsing
    have hminsub : ∀ I ∈ P', ∃ L ∈ B', L ⊆ R' ∧ ¬Disjoint I L := by
      intro I hI
      obtain ⟨L,hL,ht,hm⟩ := hmin' I hI
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcovsub : ∀ v ∈ R', ∃ L ∈ B', L ⊆ R' ∧ v ∈ L := by
      intro v hv
      obtain ⟨L,hL,ht,hm⟩ := hcovR' v hv
      refine ⟨L,hL,?_,hm⟩
      by_contra hn
      have hh := hnon' L hL hn
      omega
    have hcompat' := erdos1011_relabel_degreeCompatible π hcompat
    have hqRt : q.1 = 255 := congrArg Prod.fst hs.1
    have hqJt : q.2 = 149 := congrArg (fun p : Nat × Nat × Nat => p.2.1) hs.1
    have htt : t = 1 := congrArg (fun p : Nat × Nat × Nat => p.2.2) hs.1
    have hWval : ∃ a : Nat, a < 11 ∧ ∃ b : Nat, b < 21 ∧
      (erdos1011Row (erdos1011CapUniverse 8 7 4) (erdos1011Encode 8 R') (erdos1011Encode 8 J') a b : Int) ≤ 2 * 29 + 1 := by
      rw [hrq,hjq,hqRt,hqJt]
      exact ⟨2,by decide,6,by decide,by decide +kernel⟩
    apply erdos1011_s8eq_graph_junction (t := t) (W := 29) (smax := 2)
      (by decide) (by decide) htri' hcyc' hcap' hpart hedge'₂ heallow' hc'
      hA' hB' hPA' hcompat' hdom' hminsub hcovsub hsing' hJB' hprice'₂ hsurp' htle' htcover'
      hnon' hcovA' hcovB' hrichA' hrichB' hWval (by decide)
    rw [hrq,hjq]
    exact hs.2

#print axioms erdos1011_n41_s8l7_graph_case

end ProofLab.Erdos1011N41
