import ProofLab.Erdos1011N41StructuredModelBridge
import ProofLab.Erdos1011FamilyRelabelTight
import ProofLab.Erdos1011LPGraphJunction

namespace ProofLab.Erdos1011N41

theorem structured_lp_actualU_congr {s ell alpha : Nat} {E D : Nat → Nat → Bool}
    (h : ∀ p ∈ erdos1011CandPairs s ell, E p.1 p.2 = D p.1 p.2) :
    erdos1011LPActualUniverse s ell alpha E = erdos1011LPActualUniverse s ell alpha D := by
  unfold erdos1011LPActualUniverse
  apply List.filter_congr
  intro I _
  have he : erdos1011LPKilled s ell E I = erdos1011LPKilled s ell D I := by
    unfold erdos1011LPKilled
    congr 1
    have he : ∀ p ∈ erdos1011CandPairs s ell,
      (I.testBit p.1 && I.testBit p.2 && E p.1 p.2) =
      (I.testBit p.1 && I.testBit p.2 && D p.1 p.2) := by intro p hp; rw [h p hp]
    have hf := List.filter_congr he
    -- Compare the existence of a true candidate via nonempty filtered list.
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨p,hp,hp'⟩; exact ⟨p,hp,by rwa [← he p hp]⟩
    · rintro ⟨p,hp,hp'⟩; exact ⟨p,hp,by rwa [he p hp]⟩
  rw [he]

theorem structured_relabel_encode_card {s : Nat} (π : Equiv.Perm (Fin s)) (A : Finset (Finset (Fin s))) :
    (erdos1011EncodeFamily s (erdos1011RelabelFamily π A)).card = (erdos1011EncodeFamily s A).card := by
  unfold erdos1011EncodeFamily
  rw [Finset.card_image_of_injective _ (erdos1011_encode_injective s),Finset.card_image_of_injective _ (erdos1011_encode_injective s)]
  simp [erdos1011RelabelFamily]

theorem structured_relabel_tight_union {s : Nat} (π : Equiv.Perm (Fin s))
    (P B : Finset (Finset (Fin s))) :
    (Erdos1011.supportTightUnion P B).map π.toEmbedding =
      Erdos1011.supportTightUnion (erdos1011RelabelFamily π P) (erdos1011RelabelFamily π B) := by
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨J,hJ,hT,huJ⟩ := Erdos1011.mem_supportTightUnion_iff.mp hu
    refine Erdos1011.mem_supportTightUnion_iff.mpr ⟨J.map π.toEmbedding,Finset.mem_map.mpr ⟨J,hJ,rfl⟩,?_,Finset.mem_map.mpr ⟨u,huJ,rfl⟩⟩
    rwa [erdos1011_relabel_supportHits,Finset.card_map]
  · intro hv
    obtain ⟨J,hJ,hT,hvJ⟩ := Erdos1011.mem_supportTightUnion_iff.mp hv
    obtain ⟨I,hI,rfl⟩ := Finset.mem_map.mp hJ
    change v ∈ I.map π.toEmbedding at hvJ
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hvJ
    refine Finset.mem_map.mpr ⟨u,Erdos1011.mem_supportTightUnion_iff.mpr ⟨I,hI,?_,hu⟩,rfl⟩
    change Erdos1011.supportHits (erdos1011RelabelFamily π P) (I.map π.toEmbedding) = (I.map π.toEmbedding).card at hT
    rwa [erdos1011_relabel_supportHits,Finset.card_map] at hT

#print axioms structured_lp_actualU_congr
#print axioms structured_relabel_encode_card
#print axioms structured_relabel_tight_union
end ProofLab.Erdos1011N41
