import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,7,8,9] ![3,4,0,1,2,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 253 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,6,8,9] ![3,4,0,1,2,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 253 ∧
      erdos1011RelabelMask 10 π 169 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,6,8,9] ![3,4,0,1,2,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 253 ∧
      erdos1011RelabelMask 10 π 201 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,7,8,9] ![2,3,4,0,1,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 253 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,6,8,9] ![2,3,4,0,1,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 253 ∧
      erdos1011RelabelMask 10 π 180 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,6,8,9] ![2,3,4,0,1,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 253 ∧
      erdos1011RelabelMask 10 π 212 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,7,8,9] ![1,2,3,4,0,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 253 ∧
      erdos1011RelabelMask 10 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,6,8,9] ![1,2,3,4,0,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 253 ∧
      erdos1011RelabelMask 10 π 170 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,6,8,9] ![1,2,3,4,0,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 253 ∧
      erdos1011RelabelMask 10 π 202 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 253 ∧
      erdos1011RelabelMask 10 π 101 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,7,6,8,9] ![0,1,2,3,4,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 253 ∧
      erdos1011RelabelMask 10 π 165 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,7,5,6,8,9] ![0,1,2,3,4,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 253 ∧
      erdos1011RelabelMask 10 π 197 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,6,7,8,9] ![4,0,1,2,3,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 253 ∧
      erdos1011RelabelMask 10 π 114 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,7,6,8,9] ![4,0,1,2,3,5,7,6,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 253 ∧
      erdos1011RelabelMask 10 π 178 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,5,6,8,9] ![4,0,1,2,3,6,7,5,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 253 ∧
      erdos1011RelabelMask 10 π 210 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,6,8,7,9] ![3,4,0,1,2,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 253 ∧
      erdos1011RelabelMask 10 π 105 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,7,8,6,9] ![3,4,0,1,2,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 253 ∧
      erdos1011RelabelMask 10 π 297 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,5,8,6,9] ![3,4,0,1,2,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 253 ∧
      erdos1011RelabelMask 10 π 329 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,6,8,7,9] ![2,3,4,0,1,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 253 ∧
      erdos1011RelabelMask 10 π 116 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,7,8,6,9] ![2,3,4,0,1,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 253 ∧
      erdos1011RelabelMask 10 π 308 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,5,8,6,9] ![2,3,4,0,1,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 253 ∧
      erdos1011RelabelMask 10 π 340 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,6,8,7,9] ![1,2,3,4,0,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 253 ∧
      erdos1011RelabelMask 10 π 106 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,5,7,8,6,9] ![1,2,3,4,0,5,8,6,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 253 ∧
      erdos1011RelabelMask 10 π 298 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,7,5,8,6,9] ![1,2,3,4,0,6,8,5,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 253 ∧
      erdos1011RelabelMask 10 π 330 = 101 := by
  refine ⟨erdos1011OrbitN41S10A6L5StarR253J101P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L5StarR253J101P0Members : List (Nat × Nat) := [(239, 105), (239, 169), (239, 201), (247, 116), (247, 180), (247, 212), (251, 106), (251, 170), (251, 202), (253, 101), (253, 165), (253, 197), (254, 114), (254, 178), (254, 210), (367, 105), (367, 297), (367, 329), (375, 116), (375, 308), (375, 340), (379, 106), (379, 298), (379, 330)]

theorem erdos1011OrbitN41S10A6L5StarR253J101P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L5StarR253J101P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 253 ∧
      erdos1011RelabelMask 10 π p.2 = 101 := by
  simp only [erdos1011OrbitN41S10A6L5StarR253J101P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L5StarR253J101P0Witness23

#print axioms erdos1011OrbitN41S10A6L5StarR253J101P0Witness

end ProofLab.Erdos1011N41
