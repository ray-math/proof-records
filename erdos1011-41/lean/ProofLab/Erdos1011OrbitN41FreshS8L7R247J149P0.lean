import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L7R247J149P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7] ![2,1,0,6,5,4,3,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 247 ∧
      erdos1011RelabelMask 8 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7] ![3,4,5,6,0,1,2,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 247 ∧
      erdos1011RelabelMask 8 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7] ![1,0,6,5,4,3,2,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 247 ∧
      erdos1011RelabelMask 8 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7] ![2,3,4,5,6,0,1,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 247 ∧
      erdos1011RelabelMask 8 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7] ![0,6,5,4,3,2,1,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 239 = 247 ∧
      erdos1011RelabelMask 8 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7] ![1,2,3,4,5,6,0,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 239 = 247 ∧
      erdos1011RelabelMask 8 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 247 = 247 ∧
      erdos1011RelabelMask 8 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7] ![6,5,4,3,2,1,0,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 247 = 247 ∧
      erdos1011RelabelMask 8 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7] ![5,4,3,2,1,0,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 251 = 247 ∧
      erdos1011RelabelMask 8 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 251 = 247 ∧
      erdos1011RelabelMask 8 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7] ![4,3,2,1,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 253 = 247 ∧
      erdos1011RelabelMask 8 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7] ![5,6,0,1,2,3,4,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 253 = 247 ∧
      erdos1011RelabelMask 8 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7] ![3,2,1,0,6,5,4,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 254 = 247 ∧
      erdos1011RelabelMask 8 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7] ![4,5,6,0,1,2,3,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 254 = 247 ∧
      erdos1011RelabelMask 8 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R247J149P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R247J149P0Members : List (Nat × Nat) := [(191, 165), (191, 169), (223, 210), (223, 212), (239, 169), (239, 170), (247, 149), (247, 212), (251, 170), (251, 202), (253, 149), (253, 165), (254, 202), (254, 210)]

theorem erdos1011OrbitN41FreshS8L7R247J149P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L7R247J149P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 247 ∧
      erdos1011RelabelMask 8 π p.2 = 149 := by
  simp only [erdos1011OrbitN41FreshS8L7R247J149P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness11
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness12
  · subst p
    exact erdos1011OrbitN41FreshS8L7R247J149P0Witness13

#print axioms erdos1011OrbitN41FreshS8L7R247J149P0Witness

end ProofLab.Erdos1011N41
