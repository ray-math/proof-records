import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S9A5L7R215J149P1Perm0 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,7] ![5,6,0,1,2,3,4,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R215J149P1Witness0 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 373 = 215 ∧
      erdos1011RelabelMask 9 π 293 = 149 := by
  refine ⟨erdos1011OrbitN41S9A5L7R215J149P1Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R215J149P1Perm1 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,7] ![6,5,4,3,2,1,0,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R215J149P1Witness1 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 373 = 215 ∧
      erdos1011RelabelMask 9 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S9A5L7R215J149P1Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R215J149P1Perm2 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,7] ![5,4,3,2,1,0,6,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R215J149P1Witness2 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 378 = 215 ∧
      erdos1011RelabelMask 9 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S9A5L7R215J149P1Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R215J149P1Perm3 : Equiv.Perm (Fin 9) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,7] ![4,5,6,0,1,2,3,8,7] (by decide) (by decide)

theorem erdos1011OrbitN41S9A5L7R215J149P1Witness3 : ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π 378 = 215 ∧
      erdos1011RelabelMask 9 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S9A5L7R215J149P1Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S9A5L7R215J149P1Members : List (Nat × Nat) := [(373, 293), (373, 340), (378, 298), (378, 338)]

theorem erdos1011OrbitN41S9A5L7R215J149P1Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S9A5L7R215J149P1Members) :
    ∃ π : Equiv.Perm (Fin 9),
      Erdos1011CyclePullback π (by decide : 7 ≤ 9) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 9) ∧
      erdos1011RelabelMask 9 π p.1 = 215 ∧
      erdos1011RelabelMask 9 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S9A5L7R215J149P1Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst p
    exact erdos1011OrbitN41S9A5L7R215J149P1Witness0
  · subst p
    exact erdos1011OrbitN41S9A5L7R215J149P1Witness1
  · subst p
    exact erdos1011OrbitN41S9A5L7R215J149P1Witness2
  · subst p
    exact erdos1011OrbitN41S9A5L7R215J149P1Witness3

#print axioms erdos1011OrbitN41S9A5L7R215J149P1Witness

end ProofLab.Erdos1011N41
