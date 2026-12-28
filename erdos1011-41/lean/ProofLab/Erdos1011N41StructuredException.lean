import ProofLab.Erdos1011N41StructuredOneCase
namespace ProofLab.Erdos1011N41

theorem structured_choose_two_outside_exception {s t S u v : Nat} {U L : List Nat} {A B P : Finset Nat}
    (hu : u < s) (hv : v < s)
    (hB : ∀ I ∈ B, I ∈ U) (hPA : P ⊆ A) (hDC : Erdos1011DegreeCompatible A B)
    (hsur : (t : Int) ≤ erdos1011Surplus A B) (hW : erdos1011Weight P ≤ (t : Int)+1)
    (hdom : ∀ J ∈ B, erdos1011Weight16 J ≤ erdos1011CrossCount P J)
    (hNon : ∀ J ∈ B, J ^^^ (J &&& S) ≠ 0 → 0 < structuredExcess P J)
    (hcov : Erdos1011Coverage s B)
    (hOut : ∀ I ∈ U, (I.testBit u = true ∨ I.testBit v = true) → I ^^^ (I &&& S) ≠ 0)
    (hCand : ∀ I ∈ U, I.testBit u = true → I.testBit v = true → I ∈ L) :
    ∃ F ∈ B, F ∈ L ∧ 0 < structuredExcess P F := by
  obtain ⟨F,hF,h1⟩ := hcov u hu
  obtain ⟨K,hK,h5⟩ := hcov v hv
  have hp := hNon F hF (hOut F (hB F hF) (Or.inl h1))
  have hk := hNon K hK (hOut K (hB K hK) (Or.inr h5))
  obtain ⟨_,_,_,_,hother,_⟩ := structured_slack_one hPA hDC hdom hsur hW hF hp
  have he : K = F := by
    by_contra hn
    have hzero := hother K hK hn
    omega
  rw [he] at h5
  exact ⟨F,hF,hCand F (hB F hF) h1 h5,hp⟩

#print axioms structured_choose_two_outside_exception
end ProofLab.Erdos1011N41
