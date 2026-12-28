import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R47J33P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 47 = 47 ∧
      erdos1011RelabelMask 8 π 33 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,7] ![3,2,1,0,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 47 = 47 ∧
      erdos1011RelabelMask 8 π 40 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,7] ![2,1,0,4,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 55 = 47 ∧
      erdos1011RelabelMask 8 π 36 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 55 = 47 ∧
      erdos1011RelabelMask 8 π 48 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7] ![1,0,4,3,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 59 = 47 ∧
      erdos1011RelabelMask 8 π 34 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 59 = 47 ∧
      erdos1011RelabelMask 8 π 40 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,7] ![0,4,3,2,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 61 = 47 ∧
      erdos1011RelabelMask 8 π 33 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 61 = 47 ∧
      erdos1011RelabelMask 8 π 36 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 62 = 47 ∧
      erdos1011RelabelMask 8 π 34 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7] ![4,3,2,1,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 62 = 47 ∧
      erdos1011RelabelMask 8 π 48 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,5,7] ![0,1,2,3,4,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 79 = 47 ∧
      erdos1011RelabelMask 8 π 65 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,5,7] ![3,2,1,0,4,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 79 = 47 ∧
      erdos1011RelabelMask 8 π 72 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,5,7] ![2,1,0,4,3,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 87 = 47 ∧
      erdos1011RelabelMask 8 π 68 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,5,7] ![4,0,1,2,3,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 87 = 47 ∧
      erdos1011RelabelMask 8 π 80 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm14 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,5,7] ![1,0,4,3,2,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness14 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 91 = 47 ∧
      erdos1011RelabelMask 8 π 66 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm15 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,5,7] ![3,4,0,1,2,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness15 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 91 = 47 ∧
      erdos1011RelabelMask 8 π 72 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm16 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,5,7] ![0,4,3,2,1,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness16 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 93 = 47 ∧
      erdos1011RelabelMask 8 π 65 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm17 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,5,7] ![2,3,4,0,1,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness17 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 93 = 47 ∧
      erdos1011RelabelMask 8 π 68 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm18 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,5,7] ![1,2,3,4,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness18 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 94 = 47 ∧
      erdos1011RelabelMask 8 π 66 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm19 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7] ![4,3,2,1,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness19 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 94 = 47 ∧
      erdos1011RelabelMask 8 π 80 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm20 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,7,5] ![0,1,2,3,4,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness20 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 143 = 47 ∧
      erdos1011RelabelMask 8 π 129 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm21 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,7,5] ![3,2,1,0,4,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness21 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 143 = 47 ∧
      erdos1011RelabelMask 8 π 136 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm22 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,7,5] ![2,1,0,4,3,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness22 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 151 = 47 ∧
      erdos1011RelabelMask 8 π 132 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Perm23 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,7,5] ![4,0,1,2,3,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness23 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 151 = 47 ∧
      erdos1011RelabelMask 8 π 144 = 33 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R47J33P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R47J33P0Members : List (Nat × Nat) := [(47, 33), (47, 40), (55, 36), (55, 48), (59, 34), (59, 40), (61, 33), (61, 36), (62, 34), (62, 48), (79, 65), (79, 72), (87, 68), (87, 80), (91, 66), (91, 72), (93, 65), (93, 68), (94, 66), (94, 80), (143, 129), (143, 136), (151, 132), (151, 144)]

theorem erdos1011OrbitN41FreshS8L5R47J33P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R47J33P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 47 ∧
      erdos1011RelabelMask 8 π p.2 = 33 := by
  simp only [erdos1011OrbitN41FreshS8L5R47J33P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness11
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness12
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness13
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness14
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness15
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness16
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness17
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness18
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness19
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness20
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness21
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness22
  · subst p
    exact erdos1011OrbitN41FreshS8L5R47J33P0Witness23

#print axioms erdos1011OrbitN41FreshS8L5R47J33P0Witness

end ProofLab.Erdos1011N41
