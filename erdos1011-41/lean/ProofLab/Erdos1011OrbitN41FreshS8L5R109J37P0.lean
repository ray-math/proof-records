import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L5R109J37P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7] ![3,4,0,1,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 107 = 109 ∧
      erdos1011RelabelMask 8 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,6,7] ![3,2,1,0,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 107 = 109 ∧
      erdos1011RelabelMask 8 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,5,7] ![3,4,0,1,2,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 107 = 109 ∧
      erdos1011RelabelMask 8 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,5,7] ![3,2,1,0,4,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 107 = 109 ∧
      erdos1011RelabelMask 8 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 109 = 109 ∧
      erdos1011RelabelMask 8 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,6,7] ![0,4,3,2,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 109 = 109 ∧
      erdos1011RelabelMask 8 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,6,5,7] ![0,1,2,3,4,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 109 = 109 ∧
      erdos1011RelabelMask 8 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm7 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,6,5,7] ![0,4,3,2,1,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness7 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 109 = 109 ∧
      erdos1011RelabelMask 8 π 73 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm8 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,5,6,7] ![2,1,0,4,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness8 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 117 = 109 ∧
      erdos1011RelabelMask 8 π 37 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm9 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7] ![2,3,4,0,1,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness9 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 117 = 109 ∧
      erdos1011RelabelMask 8 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm10 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,6,5,7] ![2,1,0,4,3,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness10 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 117 = 109 ∧
      erdos1011RelabelMask 8 π 69 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm11 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,6,5,7] ![2,3,4,0,1,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness11 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 117 = 109 ∧
      erdos1011RelabelMask 8 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm12 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7] ![4,0,1,2,3,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness12 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 118 = 109 ∧
      erdos1011RelabelMask 8 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm13 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,6,7] ![4,3,2,1,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness13 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 118 = 109 ∧
      erdos1011RelabelMask 8 π 52 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm14 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,6,5,7] ![4,0,1,2,3,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness14 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 118 = 109 ∧
      erdos1011RelabelMask 8 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm15 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7] ![4,3,2,1,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness15 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 118 = 109 ∧
      erdos1011RelabelMask 8 π 84 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm16 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7] ![1,2,3,4,0,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness16 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 122 = 109 ∧
      erdos1011RelabelMask 8 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm17 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,6,7] ![1,0,4,3,2,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness17 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 122 = 109 ∧
      erdos1011RelabelMask 8 π 50 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm18 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,6,5,7] ![1,2,3,4,0,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness18 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 122 = 109 ∧
      erdos1011RelabelMask 8 π 74 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm19 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,6,5,7] ![1,0,4,3,2,6,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness19 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 122 = 109 ∧
      erdos1011RelabelMask 8 π 82 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm20 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,6] ![3,4,0,1,2,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness20 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 171 = 109 ∧
      erdos1011RelabelMask 8 π 41 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm21 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,7,6] ![3,2,1,0,4,5,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness21 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 171 = 109 ∧
      erdos1011RelabelMask 8 π 42 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm22 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,6,7,5] ![3,4,0,1,2,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness22 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 171 = 109 ∧
      erdos1011RelabelMask 8 π 137 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Perm23 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,6,7,5] ![3,2,1,0,4,7,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness23 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π 171 = 109 ∧
      erdos1011RelabelMask 8 π 138 = 37 := by
  refine ⟨erdos1011OrbitN41FreshS8L5R109J37P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L5R109J37P0Members : List (Nat × Nat) := [(107, 41), (107, 42), (107, 73), (107, 74), (109, 37), (109, 41), (109, 69), (109, 73), (117, 37), (117, 52), (117, 69), (117, 84), (118, 50), (118, 52), (118, 82), (118, 84), (122, 42), (122, 50), (122, 74), (122, 82), (171, 41), (171, 42), (171, 137), (171, 138)]

theorem erdos1011OrbitN41FreshS8L5R109J37P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L5R109J37P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 5 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 109 ∧
      erdos1011RelabelMask 8 π p.2 = 37 := by
  simp only [erdos1011OrbitN41FreshS8L5R109J37P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness6
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness7
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness8
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness9
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness10
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness11
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness12
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness13
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness14
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness15
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness16
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness17
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness18
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness19
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness20
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness21
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness22
  · subst p
    exact erdos1011OrbitN41FreshS8L5R109J37P0Witness23

#print axioms erdos1011OrbitN41FreshS8L5R109J37P0Witness

end ProofLab.Erdos1011N41
