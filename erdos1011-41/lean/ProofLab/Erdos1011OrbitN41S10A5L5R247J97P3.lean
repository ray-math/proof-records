import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A5L5R247J97P3Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,6,7,9] ![0,4,3,2,1,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 161 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,6,7,9] ![4,0,1,2,3,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 176 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,5,8,7,6,9] ![0,4,3,2,1,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 289 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,5,8,7,6,9] ![4,0,1,2,3,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 304 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,4,3,2,1,7,8,5,6,9] ![0,4,3,2,1,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 385 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,0,7,8,5,6,9] ![4,0,1,2,3,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 443 = 247 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,6,7,9] ![3,4,0,1,2,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 168 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,6,7,9] ![4,3,2,1,0,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 176 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,5,8,7,6,9] ![3,4,0,1,2,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 296 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,5,8,7,6,9] ![4,3,2,1,0,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 304 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,0,1,7,8,5,6,9] ![3,4,0,1,2,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,7,8,5,6,9] ![4,3,2,1,0,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 445 = 247 ∧
      erdos1011RelabelMask 10 π 400 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,6,7,9] ![2,3,4,0,1,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 164 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,6,7,9] ![3,2,1,0,4,5,7,8,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 168 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,5,8,7,6,9] ![2,3,4,0,1,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 292 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,5,8,7,6,9] ![3,2,1,0,4,5,8,7,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 296 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,0,1,2,7,8,5,6,9] ![2,3,4,0,1,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,4,7,8,5,6,9] ![3,2,1,0,4,7,8,5,6,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 446 = 247 ∧
      erdos1011RelabelMask 10 π 392 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,6,7,9] ![1,2,3,4,0,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 194 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,6,7,9] ![2,1,0,4,3,6,7,8,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 196 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,5,7,6,9] ![1,2,3,4,0,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 322 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,5,7,6,9] ![2,1,0,4,3,6,8,7,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 324 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,0,1,2,3,8,7,5,6,9] ![1,2,3,4,0,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 386 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,4,3,8,7,5,6,9] ![2,1,0,4,3,7,8,6,5,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π 463 = 247 ∧
      erdos1011RelabelMask 10 π 388 = 97 := by
  refine ⟨erdos1011OrbitN41S10A5L5R247J97P3Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A5L5R247J97P3Members : List (Nat × Nat) := [(443, 161), (443, 176), (443, 289), (443, 304), (443, 385), (443, 400), (445, 168), (445, 176), (445, 296), (445, 304), (445, 392), (445, 400), (446, 164), (446, 168), (446, 292), (446, 296), (446, 388), (446, 392), (463, 194), (463, 196), (463, 322), (463, 324), (463, 386), (463, 388)]

theorem erdos1011OrbitN41S10A5L5R247J97P3Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A5L5R247J97P3Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 5 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 5 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 97 := by
  simp only [erdos1011OrbitN41S10A5L5R247J97P3Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness0
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness1
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness2
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness3
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness4
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness5
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness6
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness7
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness8
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness9
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness10
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness11
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness12
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness13
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness14
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness15
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness16
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness17
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness18
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness19
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness20
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness21
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness22
  · subst p
    exact erdos1011OrbitN41S10A5L5R247J97P3Witness23

#print axioms erdos1011OrbitN41S10A5L5R247J97P3Witness

end ProofLab.Erdos1011N41
