import ProofLab.Erdos1011OrbitS8L7Bad
import ProofLab.Erdos1011PriceWitnessTable

def erdos1011PriceS8L7CoverLimit (R : Nat) : Nat := 2 * (40 - 13) + (if R = 255 then 1 else 3)

def erdos1011PriceS8L7CoverBad : List (Nat × Nat) :=
  erdos1011OrbitS8L7R55J21Members ++ (erdos1011OrbitS8L7R87J21Members ++ (erdos1011OrbitS8L7R117J21Members ++ (erdos1011OrbitS8L7R63J21Members ++ (erdos1011OrbitS8L7R119J21Members ++ (erdos1011OrbitS8L7R215J21Members ++ (erdos1011OrbitS8L7R127J21Members ++ (erdos1011OrbitS8L7R159J149Members ++ (erdos1011OrbitS8L7R215J149Members ++ (erdos1011OrbitS8L7R245J149Members ++ (erdos1011OrbitS8L7R191J149Members ++ (erdos1011OrbitS8L7R247J149Members ++ (erdos1011OrbitS8L7R255J149Members))))))))))))

def erdos1011PriceS8L7CoverReps : List (Nat × Nat) := [(55, 21), (87, 21), (117, 21), (63, 21), (119, 21), (215, 21), (127, 21), (159, 149), (215, 149), (245, 149), (191, 149), (247, 149), (255, 149)]

theorem erdos1011PriceS8L7CoverBadWitness (p : Nat × Nat) (h : p ∈ erdos1011PriceS8L7CoverBad) :
    ∃ q : Nat × Nat, q ∈ erdos1011PriceS8L7CoverReps ∧ ∃ π : Equiv.Perm (Fin 8),
      Erdos1011CyclePullback π (by decide : 7 ≤ 8) ∧
      Erdos1011CyclePullback π.symm (by decide : 7 ≤ 8) ∧
      erdos1011RelabelMask 8 π p.1 = q.1 ∧ erdos1011RelabelMask 8 π p.2 = q.2 := by
  simp only [erdos1011PriceS8L7CoverBad, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨(55, 21), by decide, erdos1011OrbitS8L7R55J21Witness p h⟩
  · exact ⟨(87, 21), by decide, erdos1011OrbitS8L7R87J21Witness p h⟩
  · exact ⟨(117, 21), by decide, erdos1011OrbitS8L7R117J21Witness p h⟩
  · exact ⟨(63, 21), by decide, erdos1011OrbitS8L7R63J21Witness p h⟩
  · exact ⟨(119, 21), by decide, erdos1011OrbitS8L7R119J21Witness p h⟩
  · exact ⟨(215, 21), by decide, erdos1011OrbitS8L7R215J21Witness p h⟩
  · exact ⟨(127, 21), by decide, erdos1011OrbitS8L7R127J21Witness p h⟩
  · exact ⟨(159, 149), by decide, erdos1011OrbitS8L7R159J149Witness p h⟩
  · exact ⟨(215, 149), by decide, erdos1011OrbitS8L7R215J149Witness p h⟩
  · exact ⟨(245, 149), by decide, erdos1011OrbitS8L7R245J149Witness p h⟩
  · exact ⟨(191, 149), by decide, erdos1011OrbitS8L7R191J149Witness p h⟩
  · exact ⟨(247, 149), by decide, erdos1011OrbitS8L7R247J149Witness p h⟩
  · exact ⟨(255, 149), by decide, erdos1011OrbitS8L7R255J149Witness p h⟩

#print axioms erdos1011PriceS8L7CoverBadWitness
