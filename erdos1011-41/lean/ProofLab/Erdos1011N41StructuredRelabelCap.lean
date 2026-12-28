import ProofLab.Erdos1011N41StructuredGraphBridge
import ProofLab.Erdos1011LPRelabelGraphAux
namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

theorem structured_actual_caps_relabel_41
    {G : SimpleGraph (Fin 41)} [DecidableRel G.Adj] {u v : Fin 41}
    (hG : HighExtremal 5 41 G) (huv : G.Adj u v)
    (hA : DistinctSupportsOn G u v (edgeSideASet G u v))
    (hB : DistinctSupportsOn G u v (edgeSideBSet G u v))
    (hs : (residualSet G u v).ncard = 10) (hbad : 311 < edgeCount G)
    (f : Fin 10 ↪ Fin 41) (hf : Set.range f = residualSet G u v)
    (π : Equiv.Perm (Fin 10))
    (hcompat : DegreeCompatible (supportFamilyA G u v) (supportFamilyB G u v)) :
    let A := erdos1011RelabelFamily π (kernelPullSupportFamilyEmbedding f (supportFamilyA G u v))
    let B := erdos1011RelabelFamily π (kernelPullSupportFamilyEmbedding f (supportFamilyB G u v))
    ((G.comap f).comap π.symm).edgeFinset.card ≤ 20 → supportSurplus A B ≤ 52 →
    (((erdos1011EncodeFamily 10 A).card ≤ 14 ∧ (erdos1011EncodeFamily 10 B).card ≤ 15) ∨
    ((erdos1011EncodeFamily 10 A).card ≤ 15 ∧ (erdos1011EncodeFamily 10 B).card ≤ 14)) := by
  intro A B he hq
  have heq := erdos1011_relabel_graph_edge_card π (G.comap f)
  have heq' := erdos1011_actual_comap_card_eq_induce_card f hf
  obtain ⟨_,_,_,hqEq⟩ := Erdos1011.Extension.pulled_support_data G hG.1.1 f hf hcompat
  have hq' : supportSurplus (supportFamilyA G u v) (supportFamilyB G u v) ≤ 52 := by
    dsimp [A,B] at hq
    rw [erdos1011_relabel_supportSurplus, ← hqEq] at hq
    exact hq
  have h := structured_actual_caps_41 hG huv hA hB hs hbad (by omega) hq' f
  dsimp [A,B]
  rw [structured_relabel_encode_card,structured_relabel_encode_card]
  exact h

#print axioms structured_actual_caps_relabel_41
end ProofLab.Erdos1011N41
