import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L7R189J133P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 175 = 189 ∧
      erdos1011RelabelMask 10 π 161 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,8,9] ![5,4,3,2,1,0,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 175 = 189 ∧
      erdos1011RelabelMask 10 π 168 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 189 ∧
      erdos1011RelabelMask 10 π 133 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,8,9] ![0,6,5,4,3,2,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 189 ∧
      erdos1011RelabelMask 10 π 161 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,8,9] ![4,3,2,1,0,6,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 189 ∧
      erdos1011RelabelMask 10 π 148 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 189 ∧
      erdos1011RelabelMask 10 π 208 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 222 = 189 ∧
      erdos1011RelabelMask 10 π 194 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,8,9] ![6,5,4,3,2,1,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 222 = 189 ∧
      erdos1011RelabelMask 10 π 208 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,8,9] ![3,2,1,0,6,5,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 235 = 189 ∧
      erdos1011RelabelMask 10 π 138 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 235 = 189 ∧
      erdos1011RelabelMask 10 π 168 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,8,9] ![2,1,0,6,5,4,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 245 = 189 ∧
      erdos1011RelabelMask 10 π 133 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 245 = 189 ∧
      erdos1011RelabelMask 10 π 148 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 250 = 189 ∧
      erdos1011RelabelMask 10 π 138 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,8,9] ![1,0,6,5,4,3,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 250 = 189 ∧
      erdos1011RelabelMask 10 π 194 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,7,9] ![5,6,0,1,2,3,4,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 303 = 189 ∧
      erdos1011RelabelMask 10 π 289 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,7,9] ![5,4,3,2,1,0,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 303 = 189 ∧
      erdos1011RelabelMask 10 π 296 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 317 = 189 ∧
      erdos1011RelabelMask 10 π 261 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,8,7,9] ![0,6,5,4,3,2,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 317 = 189 ∧
      erdos1011RelabelMask 10 π 289 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,8,7,9] ![4,3,2,1,0,6,5,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 343 = 189 ∧
      erdos1011RelabelMask 10 π 276 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,7,9] ![4,5,6,0,1,2,3,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 343 = 189 ∧
      erdos1011RelabelMask 10 π 336 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,7,9] ![6,0,1,2,3,4,5,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 189 ∧
      erdos1011RelabelMask 10 π 322 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,7,9] ![6,5,4,3,2,1,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 189 ∧
      erdos1011RelabelMask 10 π 336 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,8,7,9] ![3,2,1,0,6,5,4,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 363 = 189 ∧
      erdos1011RelabelMask 10 π 266 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,7,9] ![3,4,5,6,0,1,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 363 = 189 ∧
      erdos1011RelabelMask 10 π 296 = 133 := by
  refine ⟨erdos1011OrbitN41S10A5L7R189J133P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L7R189J133P0Members : List (Nat × Nat) := [(175, 161), (175, 168), (189, 133), (189, 161), (215, 148), (215, 208), (222, 194), (222, 208), (235, 138), (235, 168), (245, 133), (245, 148), (250, 138), (250, 194), (303, 289), (303, 296), (317, 261), (317, 289), (343, 276), (343, 336), (350, 322), (350, 336), (363, 266), (363, 296)]

theorem erdos1011OrbitN41S10A5L7R189J133P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L7R189J133P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 189 ∧
      erdos1011RelabelMask 10 π p.2 = 133 := by
  simp only [erdos1011OrbitN41S10A5L7R189J133P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L7R189J133P0Witness23

#print axioms erdos1011OrbitN41S10A5L7R189J133P0Witness

end ProofLab.Erdos1011N41
