import ProofLab.Erdos1011ConcreteRelabel

namespace ProofLab.Erdos1011N41

/- Literal orbit members; concrete proof witnesses checked by Lean. -/

def erdos1011OrbitN41FreshS8L7R253J133P0Perm0 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![2,3,4,5,6,0,1,7] ![5,6,0,1,2,3,4,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness0 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 191 = 253 ∧
      erdos1011RelabelMask 8 π 161 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm0, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm1 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![3,4,5,6,0,1,2,7] ![4,5,6,0,1,2,3,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness1 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 223 = 253 ∧
      erdos1011RelabelMask 8 π 208 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm1, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm2 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![4,5,6,0,1,2,3,7] ![3,4,5,6,0,1,2,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness2 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 239 = 253 ∧
      erdos1011RelabelMask 8 π 168 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm2, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm3 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![5,6,0,1,2,3,4,7] ![2,3,4,5,6,0,1,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness3 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 247 = 253 ∧
      erdos1011RelabelMask 8 π 148 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm3, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm4 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![6,0,1,2,3,4,5,7] ![1,2,3,4,5,6,0,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness4 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 251 = 253 ∧
      erdos1011RelabelMask 8 π 138 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm4, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm5 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![0,1,2,3,4,5,6,7] ![0,1,2,3,4,5,6,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness5 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 253 = 253 ∧
      erdos1011RelabelMask 8 π 133 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm5, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Perm6 : Equiv.Perm (Fin 8) :=
  erdos1011ExplicitPerm ![1,2,3,4,5,6,0,7] ![6,0,1,2,3,4,5,7] (by decide) (by decide)

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness6 : ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π 254 = 253 ∧
      erdos1011RelabelMask 8 π 194 = 133 := by
  refine ⟨erdos1011OrbitN41FreshS8L7R253J133P0Perm6, by decide, by decide, ?_, ?_⟩
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide
  · apply erdos1011_relabel_eq_of_bits _ (by decide)
    decide

def erdos1011OrbitN41FreshS8L7R253J133P0Members : List (Nat × Nat) := [(191, 161), (223, 208), (239, 168), (247, 148), (251, 138), (253, 133), (254, 194)]

theorem erdos1011OrbitN41FreshS8L7R253J133P0Witness (p : Nat × Nat) (h : p ∈ erdos1011OrbitN41FreshS8L7R253J133P0Members) :
    ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = 253 ∧
      erdos1011RelabelMask 8 π p.2 = 133 := by
  simp only [erdos1011OrbitN41FreshS8L7R253J133P0Members, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness0
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness1
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness2
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness3
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness4
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness5
  · subst p
    exact erdos1011OrbitN41FreshS8L7R253J133P0Witness6

#print axioms erdos1011OrbitN41FreshS8L7R253J133P0Witness

end ProofLab.Erdos1011N41
