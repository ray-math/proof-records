import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,6,7,8] ![1,2,3,4,0,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,7,8] ![1,0,4,3,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,6,8,7] ![1,2,3,4,0,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 714 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,8,7] ![1,0,4,3,2,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,5,8,6,7] ![1,2,3,4,0,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 842 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,8,6,7] ![1,0,4,3,2,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,9,8,5,6,7] ![1,2,3,4,0,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 906 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,8,5,6,7] ![1,0,4,3,2,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 986 = 493 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR493J229P8Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR493J229P8Members : List (Nat × Nat) := [(986, 458), (986, 466), (986, 714), (986, 722), (986, 842), (986, 850), (986, 906), (986, 914)]

theorem erdos1011OrbitN41S10A6L5StarR493J229P8Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR493J229P8Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 493 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR493J229P8Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR493J229P8Witness7

#print axioms erdos1011OrbitN41S10A6L5StarR493J229P8Witness

end ProofLab.Erdos1011N41
