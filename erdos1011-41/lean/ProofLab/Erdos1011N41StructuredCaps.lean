import ProofLab.Erdos1011ActualRichBranchCompact
import ProofLab.Erdos1011MaskFamilyEncode

namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

theorem structured_side_split_31 {a b : Nat} (h : a+b=31) (hp : 240 ≤ a*b) :
    (a=15 ∧ b=16) ∨ (a=16 ∧ b=15) := by
  have ha : a ≤ 31 := by omega
  interval_cases a <;> omega

theorem structured_support_cardA {n : Nat} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (supportFamilyA G u v).card ≤ (sideAFinset G u v).card := by
  classical
  unfold supportFamilyA
  apply Finset.card_image_le.trans
  apply Finset.card_le_card
  intro x hx
  exact mem_sideAFinset_iff.mpr (mem_nonemptyATypeVertices_iff.mp hx).1

theorem structured_support_cardB {n : Nat} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (supportFamilyB G u v).card ≤ (sideBFinset G u v).card := by
  classical
  unfold supportFamilyB
  apply Finset.card_image_le.trans
  apply Finset.card_le_card
  intro x hx
  exact mem_sideBFinset_iff.mpr (mem_nonemptyBTypeVertices_iff.mp hx).1

theorem structured_pulled_mask_card {n s : Nat} (f : Fin s ↪ Fin n)
    (F : Finset (Finset (Fin n))) :
    (erdos1011EncodeFamily s (kernelPullSupportFamilyEmbedding f F)).card ≤ F.card := by
  classical
  unfold erdos1011EncodeFamily kernelPullSupportFamilyEmbedding
  exact Finset.card_image_le.trans Finset.card_image_le

theorem structured_actual_caps_41
    {G : SimpleGraph (Fin 41)} [DecidableRel G.Adj] {u v : Fin 41}
    (hG : HighExtremal 5 41 G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : (residualSet G u v).ncard = 10)
    (hbad : 311 < edgeCount G)
    (he : (G.induce (residualFinset G u v : Set (Fin 41))).edgeFinset.card ≤ 20)
    (hq : supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ 52)
    (f : Fin 10 ↪ Fin 41) :
    ((erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyA G u v))).card ≤ 14 ∧
     (erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyB G u v))).card ≤ 15) ∨
    ((erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyA G u v))).card ≤ 15 ∧
     (erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyB G u v))).card ≤ 14) := by
  have hmax := edge_maximal_of_edgeCount_max hG.1 hG.2
  have hprod := edgeCount_le_full_product_plus_residual_bound_of_additive hmax huv hA hB he hq
  have hsum := full_side_degree_residual_card_sum hG.1.1 huv
  rw [hs] at hsum
  have hsplit := structured_side_split_31 (a := (sideAFinset G u v).card.succ)
    (b := (sideBFinset G u v).card.succ) (by omega) (by omega)
  have hca := (structured_pulled_mask_card f (supportFamilyA G u v)).trans (structured_support_cardA G u v)
  have hcb := (structured_pulled_mask_card f (supportFamilyB G u v)).trans (structured_support_cardB G u v)
  rcases hsplit with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · left; constructor <;> omega
  · right; constructor <;> omega

#print axioms structured_side_split_31
#print axioms structured_support_cardA
#print axioms structured_support_cardB
#print axioms structured_pulled_mask_card
#print axioms structured_actual_caps_41
end ProofLab.Erdos1011N41
