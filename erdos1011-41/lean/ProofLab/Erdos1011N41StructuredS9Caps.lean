import ProofLab.Erdos1011N41StructuredRelabelCap
namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

theorem structured_side_split_32 {a b : Nat} (h : a+b=32) (hp : 256 ≤ a*b) : a=16 ∧ b=16 := by
  have ha : a ≤ 32 := by omega
  interval_cases a <;> omega

theorem structured_actual_caps_s9_41
    {G : SimpleGraph (Fin 41)} [DecidableRel G.Adj] {u v : Fin 41}
    (hG : HighExtremal 5 41 G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : (residualSet G u v).ncard = 9) (hbad : 311 < edgeCount G)
    (he : (G.induce (residualFinset G u v : Set (Fin 41))).edgeFinset.card ≤ 15)
    (hq : supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ 41)
    (f : Fin 9 ↪ Fin 41) :
    (erdos1011EncodeFamily 9 (kernelPullSupportFamilyEmbedding f (supportFamilyA G u v))).card ≤ 15 ∧
    (erdos1011EncodeFamily 9 (kernelPullSupportFamilyEmbedding f (supportFamilyB G u v))).card ≤ 15 := by
  have hmax := edge_maximal_of_edgeCount_max hG.1 hG.2
  have hprod := edgeCount_le_full_product_plus_residual_bound_of_additive hmax huv hA hB he hq
  have hsum := full_side_degree_residual_card_sum hG.1.1 huv
  rw [hs] at hsum
  obtain ⟨ha,hb⟩ := structured_side_split_32 (a := (sideAFinset G u v).card.succ)
    (b := (sideBFinset G u v).card.succ) (by omega) (by omega)
  have hca := (structured_pulled_mask_card f (supportFamilyA G u v)).trans (structured_support_cardA G u v)
  have hcb := (structured_pulled_mask_card f (supportFamilyB G u v)).trans (structured_support_cardB G u v)
  constructor <;> omega

theorem structured_actual_caps_relabel_s9_41
    {G : SimpleGraph (Fin 41)} [DecidableRel G.Adj] {u v : Fin 41}
    (hG : HighExtremal 5 41 G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : (residualSet G u v).ncard = 9) (hbad : 311 < edgeCount G)
    (f : Fin 9 ↪ Fin 41) (hf : Set.range f = residualSet G u v)
    (π : Equiv.Perm (Fin 9))
    (hcompat : DegreeCompatible (supportFamilyA G u v) (supportFamilyB G u v)) :
    let A := erdos1011RelabelFamily π (kernelPullSupportFamilyEmbedding f (supportFamilyA G u v))
    let B := erdos1011RelabelFamily π (kernelPullSupportFamilyEmbedding f (supportFamilyB G u v))
    ((G.comap f).comap π.symm).edgeFinset.card ≤ 15 → supportSurplus A B ≤ 41 →
    (erdos1011EncodeFamily 9 A).card ≤ 15 ∧ (erdos1011EncodeFamily 9 B).card ≤ 15 := by
  intro A B he hq
  have heq := erdos1011_relabel_graph_edge_card π (G.comap f)
  have heq' := erdos1011_actual_comap_card_eq_induce_card f hf
  obtain ⟨_,_,_,hqEq⟩ := Erdos1011.Extension.pulled_support_data G hG.1.1 f hf hcompat
  have hq' : supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ 41 := by
    dsimp [A,B] at hq
    rw [erdos1011_relabel_supportSurplus, ← hqEq] at hq
    exact hq
  have h := structured_actual_caps_s9_41 hG huv hA hB hs hbad (by omega) hq' f
  dsimp [A,B]
  rw [structured_relabel_encode_card,structured_relabel_encode_card]
  exact h

#print axioms structured_side_split_32
#print axioms structured_actual_caps_s9_41
#print axioms structured_actual_caps_relabel_s9_41
end ProofLab.Erdos1011N41
