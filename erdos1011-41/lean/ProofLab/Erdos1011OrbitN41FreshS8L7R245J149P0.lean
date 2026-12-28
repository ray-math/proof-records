import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L7R245J149P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7] ![3,4,5,6,0,1,2,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 175 = 245 ∧
      erdos1011RelabelMask 8 π 169 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7] ![5,6,0,1,2,3,4,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 189 = 245 ∧
      erdos1011RelabelMask 8 π 165 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7] ![2,3,4,5,6,0,1,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 215 = 245 ∧
      erdos1011RelabelMask 8 π 212 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7] ![4,5,6,0,1,2,3,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 222 = 245 ∧
      erdos1011RelabelMask 8 π 210 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7] ![1,2,3,4,5,6,0,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 235 = 245 ∧
      erdos1011RelabelMask 8 π 170 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 245 = 245 ∧
      erdos1011RelabelMask 8 π 149 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 250 = 245 ∧
      erdos1011RelabelMask 8 π 202 = 149 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R245J149P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R245J149P0Members : List (Nat × Nat) := [(175, 169), (189, 165), (215, 212), (222, 210), (235, 170), (245, 149), (250, 202)]

theorem erdos1011OrbitN41FreshS8L7R245J149P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L7R245J149P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 245 ∧
      erdos1011RelabelMask 8 π p.2 = 149 := by
  simp only [erdos1011OrbitN41FreshS8L7R245J149P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L7R245J149P0Witness6

#print axioms erdos1011OrbitN41FreshS8L7R245J149P0Witness

end ProofLab.Erdos1011N41
