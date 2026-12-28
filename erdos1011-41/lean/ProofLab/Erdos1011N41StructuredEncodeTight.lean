import ProofLab.Erdos1011N41StructuredCaps
import ProofLab.Erdos1011N41StructuredOneCase

namespace ProofLab.Erdos1011N41

theorem structured_encode_sub {s : Nat} {I R : Finset (Fin s)} :
    erdos1011Encode s I ^^^ (erdos1011Encode s I &&& erdos1011Encode s R) = 0 ↔ I ⊆ R := by
  have h : erdos1011Encode s I ^^^ (erdos1011Encode s I &&& erdos1011Encode s R) = 0 ↔
      erdos1011Encode s I &&& erdos1011Encode s R = erdos1011Encode s I := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro v
      have hb := congrArg (fun x : Nat => x.testBit v) h
      simp only [Nat.testBit_xor] at hb
      cases h1 : (erdos1011Encode s I).testBit v <;>
        cases h2 : (erdos1011Encode s I &&& erdos1011Encode s R).testBit v <;>
        simp_all
    · intro h
      rw [h]
      simp
  rw [h, ← erdos1011_decode_subset_iff (erdos1011_encode_lt s I) (erdos1011_encode_lt s R),
      erdos1011_decode_encode, erdos1011_decode_encode]

theorem structured_encode_tight {s : Nat} {A B P : Finset (Finset (Fin s))} {R : Finset (Fin s)}
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (hPA : P ⊆ A)
    (hdom : ∀ K ∈ B, K.card ≤ Erdos1011.supportHits P K)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ ¬Disjoint I K)
    (hR : R = Erdos1011.supportTightUnion P B)
    (hcov : ∀ v ∈ R, ∃ K ∈ B, Erdos1011.supportHits P K = K.card ∧ v ∈ K)
    (hnon : ∀ K ∈ B, ¬K ⊆ R → K.card < Erdos1011.supportHits P K) :
    erdos1011EncodeFamily s P ⊆ erdos1011EncodeFamily s A ∧
    (∀ K ∈ erdos1011EncodeFamily s B, erdos1011Weight16 K ≤ erdos1011CrossCount (erdos1011EncodeFamily s P) K) ∧
    (∀ K ∈ erdos1011EncodeFamily s B, K ^^^ (K &&& erdos1011Encode s R) ≠ 0 →
      0 < structuredExcess (erdos1011EncodeFamily s P) K) ∧
    (∀ v < s, (erdos1011Encode s R).testBit v = true →
      ∃ K ∈ erdos1011EncodeFamily s B, K ^^^ (K &&& erdos1011Encode s R) = 0 ∧ K.testBit v = true) ∧
    (∀ I ∈ erdos1011EncodeFamily s P, ∃ K ∈ erdos1011EncodeFamily s B,
      K ^^^ (K &&& erdos1011Encode s R) = 0 ∧ I &&& K ≠ 0) := by
  have ht : ∀ K ∈ B, Erdos1011.supportHits P K = K.card → K ⊆ R := by
    intro K hK hEq v hv
    rw [hR]
    exact Erdos1011.mem_supportTightUnion_iff.mpr ⟨K,hK,hEq,hv⟩
  refine ⟨Finset.image_subset_image hPA, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨K',hKB,rfl⟩ := Finset.mem_image.mp hK
    rw [erdos1011_encodeFamily_cross,hw _ (erdos1011_encode_lt s K'),erdos1011_decode_encode]
    exact hdom K' hKB
  · intro K hK hn
    obtain ⟨K',hKB,rfl⟩ := Finset.mem_image.mp hK
    have h := hnon K' hKB (fun hs => hn (structured_encode_sub.mpr hs))
    unfold structuredExcess
    rw [erdos1011_encodeFamily_cross,hw _ (erdos1011_encode_lt s K'),erdos1011_decode_encode]
    omega
  · intro v hv hb
    have hvR : (⟨v,hv⟩ : Fin s) ∈ R := by
      have h := erdos1011_testBit_encode R (⟨v,hv⟩ : Fin s)
      rw [hb] at h
      simpa using h.symm
    obtain ⟨K,hKB,hKt,hvK⟩ := hcov _ hvR
    refine ⟨erdos1011Encode s K,Finset.mem_image.mpr ⟨K,hKB,rfl⟩,structured_encode_sub.mpr (ht K hKB hKt),?_⟩
    simpa [hvK] using erdos1011_testBit_encode K (⟨v,hv⟩ : Fin s)
  · intro I hI
    obtain ⟨I',hIP,rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨K,hKB,hKt,hmeet⟩ := hmin I' hIP
    refine ⟨erdos1011Encode s K,Finset.mem_image.mpr ⟨K,hKB,rfl⟩,structured_encode_sub.mpr (ht K hKB hKt),?_⟩
    intro hzero
    apply hmeet
    have h := (erdos1011_and_eq_zero_iff_disjoint (erdos1011_encode_lt s I') (erdos1011_encode_lt s K)).mp hzero
    rwa [erdos1011_decode_encode,erdos1011_decode_encode] at h

#print axioms structured_encode_sub
#print axioms structured_encode_tight
end ProofLab.Erdos1011N41
