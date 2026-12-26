import ProofLab.Erdos1011LPGraphActualIff
import ProofLab.Erdos1011LPGraphRainbowRows

/- Translate a selected graph support family into its mask Finset. -/
noncomputable def erdos1011EncodeFamily (s : Nat) (A : Finset (Finset (Fin s))) : Finset Nat :=
  A.image (erdos1011Encode s)

theorem erdos1011_encodeFamily_bound {s : Nat} (A : Finset (Finset (Fin s))) :
    ∀ m ∈ erdos1011EncodeFamily s A, m < 2 ^ s := by
  intro m hm
  obtain ⟨I,_,rfl⟩ := Finset.mem_image.mp hm
  exact erdos1011_encode_lt s I

theorem erdos1011_encodeFamily_actual {s ell alpha : Nat}
    {E : Nat → Nat → Bool} {A : Finset (Finset (Fin s))}
    (h : A ⊆ erdos1011DecodeFamily s (erdos1011LPActualUniverse s ell alpha E).toFinset) :
    ∀ m ∈ erdos1011EncodeFamily s A,
      m ∈ erdos1011CapUniverse s ell alpha ∧ erdos1011LPKilled s ell E m = 0 := by
  intro m hm
  obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
  have h' := erdos1011_lp_encode_actual_of_mem (h hI)
  obtain ⟨hU,hkill⟩ := List.mem_filter.mp h'
  exact ⟨hU,by simpa using hkill⟩

theorem erdos1011_encodeFamily_cross {s : Nat}
    (A : Finset (Finset (Fin s))) (J : Finset (Fin s)) :
    erdos1011CrossCount (erdos1011EncodeFamily s A) (erdos1011Encode s J) =
      Erdos1011.supportHits A J := by
  rw [← erdos1011_supportHits_decodeFamily
    (erdos1011_encodeFamily_bound A) (erdos1011_encode_lt s J),
    erdos1011_decode_encode]
  unfold erdos1011EncodeFamily
  rw [erdos1011_decodeFamily_encode_image]

theorem erdos1011_encodeFamily_weight {s : Nat} (A : Finset (Finset (Fin s)))
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card) :
    erdos1011Weight (erdos1011EncodeFamily s A) = (Erdos1011.supportWeight A : Int) := by
  unfold erdos1011Weight
  have h := erdos1011_supportWeight_decodeFamily (erdos1011_encodeFamily_bound A) hw
  unfold erdos1011EncodeFamily at h
  rw [erdos1011_decodeFamily_encode_image] at h
  exact_mod_cast h.symm

theorem erdos1011_encodeFamily_degreeCompatible {s : Nat}
    {A B : Finset (Finset (Fin s))}
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (h : Erdos1011.DegreeCompatible A B) :
    Erdos1011DegreeCompatible (erdos1011EncodeFamily s A) (erdos1011EncodeFamily s B) := by
  constructor
  · intro m hm
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
    change erdos1011Weight16 (erdos1011Encode s I) ≤ erdos1011CrossCount _ (erdos1011Encode s I)
    rw [erdos1011_encodeFamily_cross,hw _ (erdos1011_encode_lt s I),erdos1011_decode_encode]
    exact h.1 I hI
  · intro m hm
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hm
    change erdos1011Weight16 (erdos1011Encode s I) ≤ erdos1011CrossCount _ (erdos1011Encode s I)
    rw [erdos1011_encodeFamily_cross,hw _ (erdos1011_encode_lt s I),erdos1011_decode_encode]
    exact h.2 I hI

theorem erdos1011_encodeFamily_coverage {s : Nat} {A : Finset (Finset (Fin s))}
    (h : ∀ v : Fin s, ∃ I ∈ A, v ∈ I) :
    Erdos1011Coverage s (erdos1011EncodeFamily s A) := by
  intro v hv
  obtain ⟨I,hI,hi⟩ := h ⟨v,hv⟩
  refine ⟨erdos1011Encode s I,Finset.mem_image.mpr ⟨I,hI,rfl⟩,?_⟩
  have hb := erdos1011_testBit_encode I ⟨v,hv⟩
  simpa [hi] using hb

theorem erdos1011_encodeFamily_surplus_eq {s : Nat} {A B : Finset (Finset (Fin s))}
    (hw : ∀ k, k < 2 ^ s → erdos1011Weight16 k = (erdos1011Decode s k).card)
    (hpos : 0 < Erdos1011.supportSurplus A B) :
    erdos1011Surplus (erdos1011EncodeFamily s A) (erdos1011EncodeFamily s B) =
      (Erdos1011.supportSurplus A B : Int) := by
  have hcross : Erdos1011.supportCross A B =
      ∑ i ∈ erdos1011EncodeFamily s A, erdos1011CrossCount (erdos1011EncodeFamily s B) i := by
    unfold Erdos1011.supportCross
    have hdc := erdos1011_cross_double_count (erdos1011EncodeFamily s A) (erdos1011EncodeFamily s B)
    have hnat : (∑ j ∈ erdos1011EncodeFamily s B, erdos1011CrossCount (erdos1011EncodeFamily s A) j) =
          ∑ i ∈ erdos1011EncodeFamily s A, erdos1011CrossCount (erdos1011EncodeFamily s B) i := by
      exact_mod_cast hdc
    rw [← hnat]
    unfold erdos1011EncodeFamily
    rw [Finset.sum_image]
    swap
    · intro x hx y hy heq
      exact erdos1011_encode_injective s heq
    apply Finset.sum_congr rfl
    intro J _
    exact (erdos1011_encodeFamily_cross A J).symm
  have hA := erdos1011_supportWeight_decodeFamily (erdos1011_encodeFamily_bound A) hw
  have hB := erdos1011_supportWeight_decodeFamily (erdos1011_encodeFamily_bound B) hw
  unfold erdos1011EncodeFamily at hA hB
  rw [erdos1011_decodeFamily_encode_image] at hA hB
  have h1 : erdos1011Surplus (erdos1011EncodeFamily s A) (erdos1011EncodeFamily s B) =
      ((∑ i ∈ erdos1011EncodeFamily s A, erdos1011Weight16 i : Nat) : Int) +
      ((∑ j ∈ erdos1011EncodeFamily s B, erdos1011Weight16 j : Nat) : Int) -
      ((∑ i ∈ erdos1011EncodeFamily s A, erdos1011CrossCount (erdos1011EncodeFamily s B) i : Nat) : Int) := by
    unfold erdos1011Surplus
    push_cast
    ring
  unfold Erdos1011.supportSurplus at hpos ⊢
  change Erdos1011.supportWeight A = ∑ i ∈ erdos1011EncodeFamily s A, erdos1011Weight16 i at hA
  change Erdos1011.supportWeight B = ∑ i ∈ erdos1011EncodeFamily s B, erdos1011Weight16 i at hB
  rw [h1, ← hA, ← hB, ← hcross]
  omega


#print axioms erdos1011_encodeFamily_actual
#print axioms erdos1011_encodeFamily_cross
#print axioms erdos1011_encodeFamily_weight
#print axioms erdos1011_encodeFamily_degreeCompatible
#print axioms erdos1011_encodeFamily_coverage
#print axioms erdos1011_encodeFamily_surplus_eq
