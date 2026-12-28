import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,6,7,8] ![2,1,0,4,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 453 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,7,8] ![4,0,1,2,3,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,6,8,7] ![2,1,0,4,3,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 709 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,6,8,7] ![4,0,1,2,3,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,5,8,6,7] ![2,1,0,4,3,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 837 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,5,8,6,7] ![4,0,1,2,3,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,9,8,5,6,7] ![2,1,0,4,3,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 901 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,9,8,5,6,7] ![4,0,1,2,3,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 983 = 495 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,7,8] ![3,4,0,1,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 457 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,7,8] ![1,0,4,3,2,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 466 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,6,8,7] ![3,4,0,1,2,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 713 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,6,8,7] ![1,0,4,3,2,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 722 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,5,8,6,7] ![3,4,0,1,2,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 841 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,5,8,6,7] ![1,0,4,3,2,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 850 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,9,8,5,6,7] ![3,4,0,1,2,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 905 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,9,8,5,6,7] ![1,0,4,3,2,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 987 = 495 ∧
      erdos1011RelabelMask 10 π 914 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,6,7,8] ![0,4,3,2,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 457 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,7,8] ![2,3,4,0,1,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 468 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,6,8,7] ![0,4,3,2,1,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 713 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,6,8,7] ![2,3,4,0,1,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 724 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,5,8,6,7] ![0,4,3,2,1,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 841 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,5,8,6,7] ![2,3,4,0,1,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 852 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,9,8,5,6,7] ![0,4,3,2,1,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 905 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,9,8,5,6,7] ![2,3,4,0,1,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 989 = 495 ∧
      erdos1011RelabelMask 10 π 916 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P7Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P7Members : List (Nat × Nat) := [(983, 453), (983, 466), (983, 709), (983, 722), (983, 837), (983, 850), (983, 901), (983, 914), (987, 457), (987, 466), (987, 713), (987, 722), (987, 841), (987, 850), (987, 905), (987, 914), (989, 457), (989, 468), (989, 713), (989, 724), (989, 841), (989, 852), (989, 905), (989, 916)]

theorem erdos1011OrbitN41S10A6L5StarR495J229P7Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR495J229P7Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR495J229P7Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P7Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR495J229P7Witness

end ProofLab.Erdos1011N41
