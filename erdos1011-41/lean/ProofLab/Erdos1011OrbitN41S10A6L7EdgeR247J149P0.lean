import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,7,8,9] ![2,1,0,6,5,4,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 191 = 247 ∧
      erdos1011RelabelMask 10 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 191 = 247 ∧
      erdos1011RelabelMask 10 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,7,8,9] ![1,0,6,5,4,3,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 223 = 247 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 223 = 247 ∧
      erdos1011RelabelMask 10 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,7,8,9] ![0,6,5,4,3,2,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 247 ∧
      erdos1011RelabelMask 10 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 239 = 247 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 247 ∧
      erdos1011RelabelMask 10 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,7,8,9] ![6,5,4,3,2,1,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 247 = 247 ∧
      erdos1011RelabelMask 10 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,7,8,9] ![5,4,3,2,1,0,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 247 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 251 = 247 ∧
      erdos1011RelabelMask 10 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,3,2,1,0,6,5,7,8,9] ![4,3,2,1,0,6,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 247 ∧
      erdos1011RelabelMask 10 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 253 = 247 ∧
      erdos1011RelabelMask 10 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,2,1,0,6,5,4,7,8,9] ![3,2,1,0,6,5,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 247 ∧
      erdos1011RelabelMask 10 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 254 = 247 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,1,0,6,5,4,3,8,7,9] ![2,1,0,6,5,4,3,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 319 = 247 ∧
      erdos1011RelabelMask 10 π 293 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,7,9] ![3,4,5,6,0,1,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 319 = 247 ∧
      erdos1011RelabelMask 10 π 297 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,0,6,5,4,3,2,8,7,9] ![1,0,6,5,4,3,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 351 = 247 ∧
      erdos1011RelabelMask 10 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,7,9] ![2,3,4,5,6,0,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 351 = 247 ∧
      erdos1011RelabelMask 10 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,6,5,4,3,2,1,8,7,9] ![0,6,5,4,3,2,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 247 ∧
      erdos1011RelabelMask 10 π 297 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,7,9] ![1,2,3,4,5,6,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 367 = 247 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 247 ∧
      erdos1011RelabelMask 10 π 277 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm21 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,5,4,3,2,1,0,8,7,9] ![6,5,4,3,2,1,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness21 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 375 = 247 ∧
      erdos1011RelabelMask 10 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm21, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm22 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,4,3,2,1,0,6,8,7,9] ![5,4,3,2,1,0,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness22 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 247 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm22, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm23 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,7,9] ![6,0,1,2,3,4,5,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness23 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 379 = 247 ∧
      erdos1011RelabelMask 10 π 330 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR247J149P0Perm23, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR247J149P0Members : List (Nat × Nat) := [(191, 165), (191, 169), (223, 210), (223, 212), (239, 169), (239, 170), (247, 149), (247, 212), (251, 170), (251, 202), (253, 149), (253, 165), (254, 202), (254, 210), (319, 293), (319, 297), (351, 338), (351, 340), (367, 297), (367, 298), (375, 277), (375, 340), (379, 298), (379, 330)]

theorem erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR247J149P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 247 ∧
      erdos1011RelabelMask 10 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR247J149P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness20
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness21
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness22
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness23

#print axioms erdos1011OrbitN41S10A6L7EdgeR247J149P0Witness

end ProofLab.Erdos1011N41
