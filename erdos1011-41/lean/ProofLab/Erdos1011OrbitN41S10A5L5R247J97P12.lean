import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R247J97P12Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,6,7] ![3,4,0,1,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,9,5,6,7] ![4,3,2,1,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,5,7,6] ![3,4,0,1,2,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,9,5,7,6] ![4,3,2,1,0,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 656 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,9,7,5,6] ![3,4,0,1,2,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,9,7,5,6] ![4,3,2,1,0,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 925 = 247 ∧
      erdos1011RelabelMask 10 π 784 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,6,7] ![2,3,4,0,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,6,7] ![3,2,1,0,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,7,6] ![2,3,4,0,1,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 644 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,5,7,6] ![3,2,1,0,4,7,9,8,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 648 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,7,5,6] ![2,3,4,0,1,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 772 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,9,7,5,6] ![3,2,1,0,4,8,9,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 926 = 247 ∧
      erdos1011RelabelMask 10 π 776 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P12Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P12Members : List (Nat × Nat) := [(925, 392), (925, 400), (925, 648), (925, 656), (925, 776), (925, 784), (926, 388), (926, 392), (926, 644), (926, 648), (926, 772), (926, 776)]

theorem erdos1011OrbitN41S10A5L5R247J97P12Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R247J97P12Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R247J97P12Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P12Witness11

#print axioms erdos1011OrbitN41S10A5L5R247J97P12Witness

end ProofLab.Erdos1011N41
