import ProofLab.Erdos1011N41StructuredSlack

namespace ProofLab.Erdos1011N41

theorem structured_inter_mem_of_getElem (I : Nat) (U : List Nat) (n : Nat)
    (j : Nat) (hj : j < U.length) (hm : I &&& U[j] ≠ 0) :
    n+j ∈ erdos1011InterOf I U n := by
  induction U generalizing n j with
  | nil => simp at hj
  | cons a U ih =>
    cases j with
    | zero =>
      change I &&& a ≠ 0 at hm
      simp [erdos1011InterOf, hm]
    | succ j =>
      have hj' : j < U.length := by simpa using hj
      change I &&& U[j] ≠ 0 at hm
      have h := ih (n+1) j hj' hm
      have he : n + (j+1) = (n+1)+j := by omega
      rw [he]
      by_cases ha : I &&& a = 0 <;> simp [erdos1011InterOf, ha, h]

theorem structured_min_wit_of_model {U : List Nat} {B P : Finset Nat} {S : Nat}
    (hBU : ∀ J ∈ B, J ∈ U)
    (hbit : ∀ j (hj : j < U.length), (U[j] ^^^ (U[j] &&& S)) = 0 →
      (structuredSubSMask U S).testBit j = true)
    (hmin : ∀ I ∈ P, ∃ K ∈ B, K ^^^ (K &&& S) = 0 ∧ I &&& K ≠ 0) :
    ∀ d ∈ erdos1011ModelDataOfU U, d.2.1 ∈ P →
      ∃ j, j ∈ d.2.2.1 ∧ j < U.length ∧ (structuredSubSMask U S).testBit j = true ∧ U[j]! ∈ B := by
  intro d hd hp
  obtain ⟨K,hKB,hs,hmeet⟩ := hmin d.2.1 hp
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp (hBU K hKB)
  have hi := modelDataAux_mem_inter hd
  have hmeet' : d.2.1 &&& U[j] ≠ 0 := by rw [hget]; exact hmeet
  have hs' : U[j] ^^^ (U[j] &&& S) = 0 := by rw [hget]; exact hs
  refine ⟨j, ?_, hj, hbit j hj hs', ?_⟩
  · rw [hi]
    simpa using structured_inter_mem_of_getElem d.2.1 U 0 j hj hmeet'
  · rw [getElem!_pos U j hj, hget]
    exact hKB

#print axioms structured_inter_mem_of_getElem
#print axioms structured_min_wit_of_model
end ProofLab.Erdos1011N41
