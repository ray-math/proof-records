import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011N41S9L5Model53Actual
import ProofLab.Erdos1011N41NoGoodRow
namespace ProofLab.Erdos1011N41

def S9L5Model53Bits : List (Nat × Bool) := [(2, false), (3, true), (4, false), (5, false), (6, false), (7, false), (8, true), (13, false), (14, false), (15, true), (16, true), (17, true), (18, false), (24, false), (25, false), (26, false), (27, false), (28, false), (35, false), (36, false), (37, false), (38, false), (45, true), (46, true), (47, true), (48, false), (56, false), (57, false), (58, false), (67, false), (68, true), (78, true)]
def S9L5Model53Edge (i j : Nat) : Bool := decide ((i,j) ∈ erdos1011N41S9L5Model53Edges) && !(i == 0 && j == 4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem S9L5Model53_cut
    {K : SimpleGraph (Fin 9)} [DecidableRel K.Adj]
    {A B P : Finset (Finset (Fin 9))} {R J : Finset (Fin 9)} {F : List Nat}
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
    (hcontra : 55 < K.edgeFinset.card + Erdos1011.supportSurplus A B)
    (hcaps : K.edgeFinset.card ≤ 15 → Erdos1011.supportSurplus A B ≤ 41 →
      (erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15)
    (hcovA : ∀ v : Fin 9, ∃ I ∈ A, v ∈ I) (hcovB : ∀ v : Fin 9, ∃ I ∈ B, v ∈ I)
    (hrichA : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ A, Erdos1011Rainbow c I)
    (hrichB : ∀ c : Fin 9 → Fin 3, (∀ i j, K.Adj i j → c i ≠ c j) → ∃ I ∈ B, Erdos1011Rainbow c I) :
    (noGoodRow S9L5Model53Bits).Satisfies (erdos1011LPValuation 9 5 (erdos1011LPGraphEdge 5 K) F) := by
  classical
  apply noGoodRow_satisfied
  · intro p hp
    have hBound : ∀ p ∈ S9L5Model53Bits, p.1 < 2148 := by decide +kernel
    exact erdos1011_lpValuation_bounds _ (hBound p hp)
  · by_contra! hmatch
    have hpattern : ∀ i j : Fin 9, (i.val,j.val) ∈ erdos1011CandPairs 9 5 → (10*i.val+j.val,S9L5Model53Edge i.val j.val) ∈ S9L5Model53Bits := by decide +kernel
    have hE : ∀ p ∈ erdos1011CandPairs 9 5, erdos1011LPGraphEdge 5 K p.1 p.2 = S9L5Model53Edge p.1 p.2 := by
      intro p hp
      have hmem := erdos1011_mem_candPairs hp
      have hi : p.1 < 9 := by omega
      have hj : p.2 < 9 := hmem.2.1
      have he := hmatch _ (hpattern ⟨p.1,hi⟩ ⟨p.2,hj⟩ hp)
      rw [erdos1011_lpValuation_edge (by omega : p.1 < 10) (by omega : p.2 < 10)] at he
      cases h1 : erdos1011LPGraphEdge 5 K p.1 p.2 <;> cases h2 : S9L5Model53Edge p.1 p.2 <;> simp_all
    have hUE : erdos1011LPActualUniverse 9 5 5 (erdos1011LPGraphEdge 5 K) = erdos1011N41S9L5Model53U := by
      rw [structured_lp_actualU_congr hE]
      decide +kernel
    have hpart : (erdos1011LPAllOrderedPairs 9).Perm
        (erdos1011LPCycleOrderedPairs 5 ++ erdos1011LPNonCloseCand 9 5) := by decide +kernel
    have he := erdos1011_lp_edge_count_of_partition (by decide : 2 ≤ 5) (by decide : 5 ≤ 9) hcyc hpart
    have hc : (erdos1011CandPairs 9 5).countP (fun e => erdos1011LPGraphEdge 5 K e.1 e.2) =
      (erdos1011CandPairs 9 5).countP (fun e => S9L5Model53Edge e.1 e.2) := List.countP_congr (fun p hp => by rw [hE p hp])
    have hn : (erdos1011CandPairs 9 5).countP (fun e => S9L5Model53Edge e.1 e.2) = 10 := by decide +kernel
    rw [hc,hn] at he
    have hcard : K.edgeFinset.card = 15 := by omega
    have hordered : ∀ i j : Fin 9, i.val < j.val → K.Adj i j → (i.val,j.val) ∈ erdos1011N41S9L5Model53Edges ∨ (j.val,i.val) ∈ erdos1011N41S9L5Model53Edges := by
      intro i j hij ha
      have hbase : ∀ i j : Fin 9, i.val < j.val → ((i.val,j.val) ∉ erdos1011CandPairs 9 5 ∨ (i.val=0 ∧ j.val=4)) → (i.val,j.val) ∈ erdos1011N41S9L5Model53Edges ∨ (j.val,i.val) ∈ erdos1011N41S9L5Model53Edges := by decide +kernel
      by_cases hm : (i.val,j.val) ∈ erdos1011CandPairs 9 5
      · by_cases hz : i.val=0 ∧ j.val=4
        · exact hbase i j hij (Or.inr hz)
        · have hb : erdos1011LPGraphEdge 5 K i.val j.val = true := erdos1011_lp_graphEdge_true_of_adj ha (by simpa using hz)
          rw [hE (i.val,j.val) hm] at hb
          simp only [S9L5Model53Edge,Bool.and_eq_true,decide_eq_true_eq] at hb
          exact Or.inl hb.1
      · exact hbase i j hij (Or.inl hm)
    have hEdges : ∀ i j : Fin 9, K.Adj i j → (i.val,j.val) ∈ erdos1011N41S9L5Model53Edges ∨ (j.val,i.val) ∈ erdos1011N41S9L5Model53Edges := by
      intro i j ha
      rcases lt_or_gt_of_ne (K.ne_of_adj ha) with hij | hji
      · exact hordered _ _ hij ha
      · exact (hordered _ _ hji ha.symm).symm
    have hpr := hprice _ (hPA.trans hA) le_rfl 0 8
    rw [hUE] at hA hB hpr
    exact S9L5Model53_actual hA hB hEdges hPA hDC hRmask hJmask hdom hmin hR hcov hnon hpr (by omega) (hcaps (by omega)) hcovA hcovB hrichA hrichB

#print axioms S9L5Model53_cut
end ProofLab.Erdos1011N41
