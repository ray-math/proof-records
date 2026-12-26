import ProofLab.Erdos1011ConcreteRelabel

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitS8L7R247J149Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7] ![2,1,0,6,5,4,3,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 247 ∧
      erdos1011RelabelMask 8 π 165 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7] ![3,4,5,6,0,1,2,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 247 ∧
      erdos1011RelabelMask 8 π 169 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7] ![1,0,6,5,4,3,2,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 247 ∧
      erdos1011RelabelMask 8 π 210 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7] ![2,3,4,5,6,0,1,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 247 ∧
      erdos1011RelabelMask 8 π 212 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7] ![0,6,5,4,3,2,1,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 239 = 247 ∧
      erdos1011RelabelMask 8 π 169 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7] ![1,2,3,4,5,6,0,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 239 = 247 ∧
      erdos1011RelabelMask 8 π 170 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 247 = 247 ∧
      erdos1011RelabelMask 8 π 149 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7] ![6,5,4,3,2,1,0,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 247 = 247 ∧
      erdos1011RelabelMask 8 π 212 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7] ![5,4,3,2,1,0,6,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 251 = 247 ∧
      erdos1011RelabelMask 8 π 170 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 251 = 247 ∧
      erdos1011RelabelMask 8 π 202 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7] ![4,3,2,1,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 253 = 247 ∧
      erdos1011RelabelMask 8 π 149 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7] ![5,6,0,1,2,3,4,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 253 = 247 ∧
      erdos1011RelabelMask 8 π 165 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7] ![3,2,1,0,6,5,4,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 254 = 247 ∧
      erdos1011RelabelMask 8 π 202 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7] ![4,5,6,0,1,2,3,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R247J149Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 254 = 247 ∧
      erdos1011RelabelMask 8 π 210 = 149 := by
  refine ⟨erdos1011OrbitS8L7R247J149Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R247J149Members : List (Nat × Nat) := [(191, 165), (191, 169), (223, 210), (223, 212), (239, 169), (239, 170), (247, 149), (247, 212), (251, 170), (251, 202), (253, 149), (253, 165), (254, 202), (254, 210)]

theorem erdos1011OrbitS8L7R247J149Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitS8L7R247J149Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 247 ∧
      erdos1011RelabelMask 8 π p.2 = 149 := by
  simp only [erdos1011OrbitS8L7R247J149Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness0
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness1
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness2
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness3
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness4
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness5
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness6
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness7
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness8
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness9
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness10
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness11
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness12
  · subst p
    exact erdos1011OrbitS8L7R247J149Witness13

#print axioms erdos1011OrbitS8L7R247J149Witness
