import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011N41R255E10Model27OrbitDefs
import ProofLab.Erdos1011N41R255E10Model24Actual
import ProofLab.Erdos1011LPRelabelGraphAux
import ProofLab.Erdos1011N41NoGoodRow
namespace ProofLab.Erdos1011N41

def R255E10Model27Bits : List (Nat × Bool) := [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (13, false), (14, false), (15, true), (16, true), (17, false), (18, false), (19, false), (24, true), (25, false), (26, false), (27, false), (28, false), (29, false), (35, true), (36, true), (37, false), (38, false), (39, false), (45, false), (46, false), (47, false), (48, false), (49, false), (56, false), (57, false), (58, false), (59, false), (67, false), (68, false), (69, false), (78, false), (79, false), (89, false)]
def R255E10Model27Edge (i j : Nat) : Bool := decide ((i,j) ∈ erdos1011N41R255E10Model27Edges) && !(i == 0 && j == 4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem R255E10Model27_cut
    {K : SimpleGraph (Fin 10)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 10))} {R J : Finset (Fin 10)} {F : List Nat}
    (hcyc : Erdos1011.cycleGraph 10 5 ≤ K)
    (hA : A ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 7 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hB : B ⊆ erdos1011DecodeFamily 10 (erdos1011LPActualUniverse 10 5 7 (erdos1011LPGraphEdge 5 K)).toFinset)
    (hPA : P ⊆ A) (hDC : Erdos1011.DegreeCompatible A B)
    (hRmask : erdos1011Encode 10 R = 255) (hJmask : erdos1011Encode 10 J = 229)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K)
    (hprice : ∀ U' : Finset (Finset (Fin 10)), P ⊆ U' → U' ⊆ erdos1011DecodeFamily 10
      (erdos1011LPActualUniverse 10 5 7 (erdos1011LPGraphEdge 5 K)).toFinset →
      ∀ a b : Nat, 2 * Erdos1011.supportWeight P ≤ Erdos1011.Packing.Uniform.value U' R J a b)
    (hcontra : 71 < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hcaps : K.edgeFinset.card ≤ 10 → Erdos1011.supportSurplus A B ≤ 62 →
      ((erdos1011EncodeFamily 10 A).card ≤ 14 ∧ (erdos1011EncodeFamily 10 B).card ≤ 15) ∨
      ((erdos1011EncodeFamily 10 A).card ≤ 15 ∧ (erdos1011EncodeFamily 10 B).card ≤ 14))
    (hcovA : ∀ v : Fin 10, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 10, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 10 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) :
    (noGoodRow R255E10Model27Bits).Satisfies (erdos1011LPValuation 10 5 (erdos1011LPGraphEdge 5 K) F) := by
  classical
  apply noGoodRow_satisfied
  · intro p hp
    have hBound : ∀ p ∈ R255E10Model27Bits, p.1 < 2148 := by decide +kernel
    exact erdos1011_lpValuation_bounds _ (hBound p hp)
  · by_contra! hmatch
    have hpattern : ∀ i j : Fin 10, (i.val,j.val) ∈ erdos1011CandPairs 10 5 → (10*i.val+j.val,R255E10Model27Edge i.val j.val) ∈ R255E10Model27Bits := by decide +kernel
    have hE : ∀ p ∈ erdos1011CandPairs 10 5, erdos1011LPGraphEdge 5 K p.1 p.2 = R255E10Model27Edge p.1 p.2 := by
      intro p hp
      have hmem := erdos1011_mem_candPairs hp
      have hi : p.1 < 10 := by omega
      have hj : p.2 < 10 := hmem.2.1
      have he := hmatch _ (hpattern ⟨p.1,hi⟩ ⟨p.2,hj⟩ hp)
      rw [erdos1011_lpValuation_edge hi hj] at he
      cases h1 : erdos1011LPGraphEdge 5 K p.1 p.2 <;> cases h2 : R255E10Model27Edge p.1 p.2 <;> simp_all
    have hUE : erdos1011LPActualUniverse 10 5 7 (erdos1011LPGraphEdge 5 K) = erdos1011N41R255E10Model27U := by
      rw [structured_lp_actualU_congr hE]
      decide +kernel
    have hpart : (erdos1011LPAllOrderedPairs 10).Perm
        (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 10 5) := by decide +kernel
    have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hpart
    have hc : (erdos1011CandPairs 10 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) =
      (erdos1011CandPairs 10 5).countP (fun e => R255E10Model27Edge e.1 e.2) := List.countP_congr (fun p hp => by rw [hE p hp])
    have hn : (erdos1011CandPairs 10 5).countP (fun e => R255E10Model27Edge e.1 e.2) = 5 := by decide +kernel
    rw [hc,hn] at he
    have hcard : K.edgeFinset.card = 10 := by omega
    have hordered : ∀ i j : Fin 10, i.val < j.val → K.Adj i j → (i.val,j.val) ∈ erdos1011N41R255E10Model27Edges ∨ (j.val,i.val) ∈ erdos1011N41R255E10Model27Edges := by
      intro i j hij ha
      have hbase : ∀ i j : Fin 10, i.val < j.val → ((i.val,j.val) ∉ erdos1011CandPairs 10 5 ∨ (i.val=0 ∧ j.val=4)) → (i.val,j.val) ∈ erdos1011N41R255E10Model27Edges ∨ (j.val,i.val) ∈ erdos1011N41R255E10Model27Edges := by decide +kernel
      by_cases hm : (i.val,j.val) ∈ erdos1011CandPairs 10 5
      · by_cases hz : i.val=0 ∧ j.val=4
        · exact hbase i j hij (Or.inr hz)
        · have hb : erdos1011LPGraphEdge 5 K i.val j.val = true := erdos1011_lp_graphEdge_true_of_adj ha (by simpa using hz)
          rw [hE (i.val,j.val) hm] at hb
          simp only [R255E10Model27Edge,Bool.and_eq_true,decide_eq_true_eq] at hb
          exact Or.inl hb.1
      · exact hbase i j hij (Or.inl hm)
    have hEdges : ∀ i j : Fin 10, K.Adj i j → (i.val,j.val) ∈ erdos1011N41R255E10Model27Edges ∨ (j.val,i.val) ∈ erdos1011N41R255E10Model27Edges := by
      intro i j ha
      rcases lt_or_gt_of_ne (K.ne_of_adj ha) with hij | hji
      · exact hordered _ _ hij ha
      · exact (hordered _ _ hji ha.symm).symm
    let π := R255E10Model27OrbitPerm
    let K' := K.comap π.symm
    let A' := erdos1011RelabelFamily π A
    let B' := erdos1011RelabelFamily π B
    let P' := erdos1011RelabelFamily π P
    let R' := R.map π.toEmbedding
    let J' := J.map π.toEmbedding
    rw [hUE] at hA hB hprice
    have hUm : erdos1011RelabelFamily π (erdos1011DecodeFamily 10 erdos1011N41R255E10Model27U.toFinset) =
        erdos1011DecodeFamily 10 erdos1011N41R255E10Model24U.toFinset := by decide +kernel
    have hA' : A' ⊆ erdos1011DecodeFamily 10 erdos1011N41R255E10Model24U.toFinset := by
      rw [← hUm]
      exact (erdos1011_relabel_family_subset π).mpr hA
    have hB' : B' ⊆ erdos1011DecodeFamily 10 erdos1011N41R255E10Model24U.toFinset := by
      rw [← hUm]
      exact (erdos1011_relabel_family_subset π).mpr hB
    have hPA' : P' ⊆ A' := (erdos1011_relabel_family_subset π).mpr hPA
    have hEcheck : ∀ i j : Fin 10,
        ((π.symm i).val,(π.symm j).val) ∈ erdos1011N41R255E10Model27Edges ∨ ((π.symm j).val,(π.symm i).val) ∈ erdos1011N41R255E10Model27Edges →
        (i.val,j.val) ∈ erdos1011N41R255E10Model24Edges ∨ (j.val,i.val) ∈ erdos1011N41R255E10Model24Edges := by decide +kernel
    have hEdges' : ∀ i j : Fin 10, K'.Adj i j →
        (i.val,j.val) ∈ erdos1011N41R255E10Model24Edges ∨ (j.val,i.val) ∈ erdos1011N41R255E10Model24Edges := by
      intro i j hij
      exact hEcheck i j (hEdges (π.symm i) (π.symm j) hij)
    have hrmask' : erdos1011Encode 10 R' = 255 := by
      rw [← erdos1011_relabel_encode,hRmask]
      apply erdos1011_relabel_eq_of_bits _ (by decide)
      decide +kernel
    have hjmask' : erdos1011Encode 10 J' = 229 := by
      rw [← erdos1011_relabel_encode,hJmask]
      apply erdos1011_relabel_eq_of_bits _ (by decide)
      decide +kernel
    have hdom' := erdos1011_relabel_dom π hdom
    have hmin' := erdos1011_relabel_minimal π hmin
    have hcovR' := erdos1011_relabel_tight_cover π hcov
    have hDC' := erdos1011_relabel_degreeCompatible π hDC
    have hnon' := erdos1011_relabel_nontight π hnon
    have hR' : R' = Erdos1011.supportTightUnion P' B' := by
      change R.map π.toEmbedding = Erdos1011.supportTightUnion (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B)
      rw [hR]
      exact structured_relabel_tight_union π P B
    have hpr' := erdos1011_relabel_tight_prices π hprice
    rw [hUm] at hpr'
    have hpr := hpr' _ (hPA'.trans hA') le_rfl 3 12
    have hsur' : 62 ≤ Erdos1011.supportSurplus A' B' := by
      change 62 ≤ Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B)
      rw [erdos1011_relabel_supportSurplus]
      omega
    have hcaps' : Erdos1011.supportSurplus A' B' ≤ 62 →
        ((erdos1011EncodeFamily 10 A').card ≤ 14 ∧ (erdos1011EncodeFamily 10 B').card ≤ 15) ∨
        ((erdos1011EncodeFamily 10 A').card ≤ 15 ∧ (erdos1011EncodeFamily 10 B').card ≤ 14) := by
      change Erdos1011.supportSurplus (erdos1011RelabelFamily π A) (erdos1011RelabelFamily π B) ≤ 62 →
        ((erdos1011EncodeFamily 10 (erdos1011RelabelFamily π A)).card ≤ 14 ∧ (erdos1011EncodeFamily 10 (erdos1011RelabelFamily π B)).card ≤ 15) ∨
        ((erdos1011EncodeFamily 10 (erdos1011RelabelFamily π A)).card ≤ 15 ∧ (erdos1011EncodeFamily 10 (erdos1011RelabelFamily π B)).card ≤ 14)
      simpa only [erdos1011_relabel_supportSurplus,structured_relabel_encode_card] using hcaps (by omega)
    have hcovA' := erdos1011_relabel_coverage π hcovA
    have hcovB' := erdos1011_relabel_coverage π hcovB
    have hrichA' := erdos1011_relabel_rich π hrichA
    have hrichB' := erdos1011_relabel_rich π hrichB
    exact R255E10Model24_actual hA' hB' hEdges' hPA' hDC' hrmask' hjmask' hdom' hmin' hR' hcovR' hnon' hpr hsur' hcaps' hcovA' hcovB' hrichA' hrichB'

#print axioms R255E10Model27_cut
end ProofLab.Erdos1011N41
