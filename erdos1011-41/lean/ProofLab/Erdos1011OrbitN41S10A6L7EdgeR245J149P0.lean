import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm0 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7,8,9] ![3,4,5,6,0,1,2,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness0 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 175 = 245 ∧
      erdos1011RelabelMask 10 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm1 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7,8,9] ![5,6,0,1,2,3,4,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness1 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 189 = 245 ∧
      erdos1011RelabelMask 10 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm2 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7,8,9] ![2,3,4,5,6,0,1,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness2 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 215 = 245 ∧
      erdos1011RelabelMask 10 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm3 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7,8,9] ![4,5,6,0,1,2,3,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness3 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 222 = 245 ∧
      erdos1011RelabelMask 10 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm4 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7,8,9] ![1,2,3,4,5,6,0,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness4 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 235 = 245 ∧
      erdos1011RelabelMask 10 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm5 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7,8,9] ![0,1,2,3,4,5,6,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness5 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 245 = 245 ∧
      erdos1011RelabelMask 10 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm6 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7,8,9] ![6,0,1,2,3,4,5,7,8,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness6 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 250 = 245 ∧
      erdos1011RelabelMask 10 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm7 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,7,9] ![3,4,5,6,0,1,2,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness7 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 303 = 245 ∧
      erdos1011RelabelMask 10 π 297 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm7, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm8 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,7,9] ![5,6,0,1,2,3,4,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness8 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 317 = 245 ∧
      erdos1011RelabelMask 10 π 293 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm8, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm9 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,7,9] ![2,3,4,5,6,0,1,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness9 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 343 = 245 ∧
      erdos1011RelabelMask 10 π 340 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm9, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm10 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,7,9] ![4,5,6,0,1,2,3,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness10 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 350 = 245 ∧
      erdos1011RelabelMask 10 π 338 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm10, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm11 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,7,9] ![1,2,3,4,5,6,0,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness11 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 363 = 245 ∧
      erdos1011RelabelMask 10 π 298 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm11, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm12 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,7,9] ![0,1,2,3,4,5,6,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness12 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 373 = 245 ∧
      erdos1011RelabelMask 10 π 277 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm12, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm13 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,7,9] ![6,0,1,2,3,4,5,8,7,9] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness13 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 378 = 245 ∧
      erdos1011RelabelMask 10 π 330 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm13, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm14 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,8,9,7] ![3,4,5,6,0,1,2,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness14 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 559 = 245 ∧
      erdos1011RelabelMask 10 π 553 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm14, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm15 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,8,9,7] ![5,6,0,1,2,3,4,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness15 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 573 = 245 ∧
      erdos1011RelabelMask 10 π 549 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm15, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm16 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,8,9,7] ![2,3,4,5,6,0,1,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness16 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 599 = 245 ∧
      erdos1011RelabelMask 10 π 596 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm16, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm17 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,8,9,7] ![4,5,6,0,1,2,3,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness17 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 606 = 245 ∧
      erdos1011RelabelMask 10 π 594 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm17, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm18 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,8,9,7] ![1,2,3,4,5,6,0,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness18 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 619 = 245 ∧
      erdos1011RelabelMask 10 π 554 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm18, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm19 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,8,9,7] ![0,1,2,3,4,5,6,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness19 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 629 = 245 ∧
      erdos1011RelabelMask 10 π 533 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm19, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm20 : Equiv.Perm (Fin 10) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,8,9,7] ![6,0,1,2,3,4,5,9,7,8] (by decide) (by decide)

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness20 : ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π 634 = 245 ∧
      erdos1011RelabelMask 10 π 586 = 149 := by
  refine ⟨erdos1011OrbitN41S10A6L7EdgeR245J149P0Perm20, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41S10A6L7EdgeR245J149P0Members : List (Nat × Nat) := [(175, 169), (189, 165), (215, 212), (222, 210), (235, 170), (245, 149), (250, 202), (303, 297), (317, 293), (343, 340), (350, 338), (363, 298), (373, 277), (378, 330), (559, 553), (573, 549), (599, 596), (606, 594), (619, 554), (629, 533), (634, 586)]

theorem erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41S10A6L7EdgeR245J149P0Members) :
    ∃ π : Equiv.Perm (Fin 10),
      Erdos1011CyclePullback π (by decide : 7 ≤ 10) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 10) ∧
      erdos1011RelabelMask 10 π p.1 = 245 ∧
      erdos1011RelabelMask 10 π p.2 = 149 := by
  simp only [erdos1011OrbitN41S10A6L7EdgeR245J149P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness0
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness1
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness2
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness3
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness4
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness5
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness6
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness7
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness8
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness9
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness10
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness11
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness12
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness13
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness14
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness15
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness16
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness17
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness18
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness19
  · subst p
    exact erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness20

#print axioms erdos1011OrbitN41S10A6L7EdgeR245J149P0Witness

end ProofLab.Erdos1011N41
