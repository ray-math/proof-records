import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,8,9,6,7] ![0,1,2,3,4,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 247 ∧
      erdos1011RelabelMask 10 π 801 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,5,8,9,6,7] ![1,0,4,3,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 823 = 247 ∧
      erdos1011RelabelMask 10 π 802 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,9,6,7] ![0,4,3,2,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 247 ∧
      erdos1011RelabelMask 10 π 801 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,9,6,7] ![4,0,1,2,3,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 827 = 247 ∧
      erdos1011RelabelMask 10 π 816 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,9,6,7] ![3,4,0,1,2,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 247 ∧
      erdos1011RelabelMask 10 π 808 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,9,6,7] ![4,3,2,1,0,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 829 = 247 ∧
      erdos1011RelabelMask 10 π 816 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,9,6,7] ![2,3,4,0,1,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 247 ∧
      erdos1011RelabelMask 10 π 804 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,9,6,7] ![3,2,1,0,4,5,8,9,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 830 = 247 ∧
      erdos1011RelabelMask 10 π 808 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,9,6,7] ![1,2,3,4,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 247 ∧
      erdos1011RelabelMask 10 π 834 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,9,6,7] ![2,1,0,4,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 847 = 247 ∧
      erdos1011RelabelMask 10 π 836 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,5,9,6,7] ![0,1,2,3,4,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 247 ∧
      erdos1011RelabelMask 10 π 833 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,5,9,6,7] ![1,0,4,3,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 855 = 247 ∧
      erdos1011RelabelMask 10 π 834 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,5,9,6,7] ![0,4,3,2,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 247 ∧
      erdos1011RelabelMask 10 π 833 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,5,9,6,7] ![4,0,1,2,3,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 859 = 247 ∧
      erdos1011RelabelMask 10 π 848 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,8,5,9,6,7] ![3,4,0,1,2,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 247 ∧
      erdos1011RelabelMask 10 π 840 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,8,5,9,6,7] ![4,3,2,1,0,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 861 = 247 ∧
      erdos1011RelabelMask 10 π 848 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,8,5,9,6,7] ![2,3,4,0,1,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 247 ∧
      erdos1011RelabelMask 10 π 836 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,8,5,9,6,7] ![3,2,1,0,4,6,8,9,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 862 = 247 ∧
      erdos1011RelabelMask 10 π 840 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,9,5,6,7] ![1,2,3,4,0,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 247 ∧
      erdos1011RelabelMask 10 π 898 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,9,5,6,7] ![2,1,0,4,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 911 = 247 ∧
      erdos1011RelabelMask 10 π 900 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,8,9,5,6,7] ![0,1,2,3,4,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 247 ∧
      erdos1011RelabelMask 10 π 897 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,4,3,2,8,9,5,6,7] ![1,0,4,3,2,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 919 = 247 ∧
      erdos1011RelabelMask 10 π 898 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,8,9,5,6,7] ![0,4,3,2,1,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 247 ∧
      erdos1011RelabelMask 10 π 897 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,8,9,5,6,7] ![4,0,1,2,3,7,8,9,5,6] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 923 = 247 ∧
      erdos1011RelabelMask 10 π 912 = 225 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR247J225P3Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR247J225P3Members : List (Nat × Nat) := [(823, 801), (823, 802), (827, 801), (827, 816), (829, 808), (829, 816), (830, 804), (830, 808), (847, 834), (847, 836), (855, 833), (855, 834), (859, 833), (859, 848), (861, 840), (861, 848), (862, 836), (862, 840), (911, 898), (911, 900), (919, 897), (919, 898), (923, 897), (923, 912)]

theorem erdos1011OrbitN41S10A6L5StarR247J225P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR247J225P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 225 := by
  simp only [erdos1011OrbitN41S10A6L5StarR247J225P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR247J225P3Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR247J225P3Witness

end ProofLab.Erdos1011N41
