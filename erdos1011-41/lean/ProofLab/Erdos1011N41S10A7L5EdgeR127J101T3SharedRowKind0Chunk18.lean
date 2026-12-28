import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1624 : Erdos1011Row := ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1625 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1646 : Erdos1011Row := ⟨[(27, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1647 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1658 : Erdos1011Row := ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1659 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1662 : Erdos1011Row := ⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1663 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1682 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1685 : Erdos1011Row := ⟨[(7, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1686 : Erdos1011Row := ⟨[(9, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1688 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row1624,n41SharedS10A7L5EdgeR127J101T3Kind0Row1625,n41SharedS10A7L5EdgeR127J101T3Kind0Row1646,n41SharedS10A7L5EdgeR127J101T3Kind0Row1647,n41SharedS10A7L5EdgeR127J101T3Kind0Row1658,n41SharedS10A7L5EdgeR127J101T3Kind0Row1659,n41SharedS10A7L5EdgeR127J101T3Kind0Row1662,n41SharedS10A7L5EdgeR127J101T3Kind0Row1663,n41SharedS10A7L5EdgeR127J101T3Kind0Row1682,n41SharedS10A7L5EdgeR127J101T3Kind0Row1685,n41SharedS10A7L5EdgeR127J101T3Kind0Row1686,n41SharedS10A7L5EdgeR127J101T3Kind0Row1688]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [1624, 1625, 1646, 1647, 1658, 1659, 1662, 1663, 1682, 1685, 1686, 1688] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1624_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1624 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1624_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1625_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1625 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1625_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1646_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1646 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1646_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1647_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1647 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1647_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1658_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1658 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1658_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1659_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1659 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1659_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1662_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1662 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1662_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1663_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1663 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1663_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1682_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1682 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1682_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1685_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1685 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1685_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1686_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1686 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1686_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1688_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1688 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1688_sub
end ProofLab.Erdos1011N41
