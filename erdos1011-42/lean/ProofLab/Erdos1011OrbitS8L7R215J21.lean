import ProofLab.Erdos1011ConcreteRelabel

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitS8L7R215J21Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7] ![2,1,0,6,5,4,3,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 175 = 215 ∧
      erdos1011RelabelMask 8 π 37 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7] ![1,2,3,4,5,6,0,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 175 = 215 ∧
      erdos1011RelabelMask 8 π 42 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7] ![4,3,2,1,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 189 = 215 ∧
      erdos1011RelabelMask 8 π 21 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7] ![3,4,5,6,0,1,2,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 189 = 215 ∧
      erdos1011RelabelMask 8 π 41 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 215 = 215 ∧
      erdos1011RelabelMask 8 π 21 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7] ![1,0,6,5,4,3,2,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 215 = 215 ∧
      erdos1011RelabelMask 8 π 82 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7] ![3,2,1,0,6,5,4,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 215 ∧
      erdos1011RelabelMask 8 π 74 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7] ![2,3,4,5,6,0,1,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 215 ∧
      erdos1011RelabelMask 8 π 84 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7] ![0,6,5,4,3,2,1,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 235 = 215 ∧
      erdos1011RelabelMask 8 π 41 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 235 = 215 ∧
      erdos1011RelabelMask 8 π 74 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7] ![5,6,0,1,2,3,4,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 245 = 215 ∧
      erdos1011RelabelMask 8 π 37 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7] ![6,5,4,3,2,1,0,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 245 = 215 ∧
      erdos1011RelabelMask 8 π 84 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7] ![5,4,3,2,1,0,6,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 215 ∧
      erdos1011RelabelMask 8 π 42 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7] ![4,5,6,0,1,2,3,7] (by decide) (by decide)

theorem erdos1011OrbitS8L7R215J21Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 215 ∧
      erdos1011RelabelMask 8 π 82 = 21 := by
  refine ⟨erdos1011OrbitS8L7R215J21Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitS8L7R215J21Members : List (Nat × Nat) := [(175, 37), (175, 42), (189, 21), (189, 41), (215, 21), (215, 82), (222, 74), (222, 84), (235, 41), (235, 74), (245, 37), (245, 84), (250, 42), (250, 82)]

theorem erdos1011OrbitS8L7R215J21Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitS8L7R215J21Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 215 ∧
      erdos1011RelabelMask 8 π p.2 = 21 := by
  simp only [erdos1011OrbitS8L7R215J21Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness0
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness1
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness2
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness3
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness4
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness5
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness6
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness7
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness8
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness9
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness10
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness11
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness12
  · subst p
    exact erdos1011OrbitS8L7R215J21Witness13

#print axioms erdos1011OrbitS8L7R215J21Witness
