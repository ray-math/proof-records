import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,9,6,7,8] ![0,4,3,2,1,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 425 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,6,7,8] ![2,3,4,0,1,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,9,6,8,7] ![0,4,3,2,1,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 681 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,6,8,7] ![2,3,4,0,1,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 692 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,9,8,6,7] ![0,4,3,2,1,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 809 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,9,8,6,7] ![2,3,4,0,1,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 820 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,9,5,6,7] ![0,4,3,2,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 905 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,9,5,6,7] ![2,3,4,0,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 957 = 495 ∧
      erdos1011RelabelMask 10 π 916 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,6,7,8] ![1,2,3,4,0,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 426 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,9,6,7,8] ![4,3,2,1,0,5,7,8,9,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 436 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,6,8,7] ![1,2,3,4,0,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 682 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,9,6,8,7] ![4,3,2,1,0,5,7,9,8,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 692 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,9,8,6,7] ![1,2,3,4,0,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 810 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,9,8,6,7] ![4,3,2,1,0,5,8,9,7,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 820 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,9,5,6,7] ![1,2,3,4,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 906 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,9,5,6,7] ![4,3,2,1,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 958 = 495 ∧
      erdos1011RelabelMask 10 π 916 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,6,7,8] ![0,1,2,3,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 453 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,6,7,8] ![3,2,1,0,4,6,7,8,9,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 458 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,6,8,7] ![0,1,2,3,4,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 709 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,6,8,7] ![3,2,1,0,4,6,7,9,8,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 714 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,5,8,6,7] ![0,1,2,3,4,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 837 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,5,8,6,7] ![3,2,1,0,4,6,8,9,7,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 842 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,9,8,5,6,7] ![0,1,2,3,4,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 901 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,9,8,5,6,7] ![3,2,1,0,4,7,8,9,6,5] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 975 = 495 ∧
      erdos1011RelabelMask 10 π 906 = 229 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR495J229P6Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR495J229P6Members : List (Nat × Nat) := [(957, 425), (957, 436), (957, 681), (957, 692), (957, 809), (957, 820), (957, 905), (957, 916), (958, 426), (958, 436), (958, 682), (958, 692), (958, 810), (958, 820), (958, 906), (958, 916), (975, 453), (975, 458), (975, 709), (975, 714), (975, 837), (975, 842), (975, 901), (975, 906)]

theorem erdos1011OrbitN41S10A6L5StarR495J229P6Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR495J229P6Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 495 ∧
      erdos1011RelabelMask 10 π p.2 = 229 := by
  simp only [erdos1011OrbitN41S10A6L5StarR495J229P6Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR495J229P6Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR495J229P6Witness

end ProofLab.Erdos1011N41
