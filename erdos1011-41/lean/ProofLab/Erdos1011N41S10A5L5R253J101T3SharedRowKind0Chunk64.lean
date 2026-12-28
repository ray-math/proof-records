import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1674 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1675 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1676 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1677 : Erdos1011Row := ⟨[(901, (1 : Int)), (5, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1679 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1680 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1681 : Erdos1011Row := ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1682 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1685 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1686 : Erdos1011Row := ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1688 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1689 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk64 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1674,n41SharedS10A5L5R253J101T3Kind0Row1675,n41SharedS10A5L5R253J101T3Kind0Row1676,n41SharedS10A5L5R253J101T3Kind0Row1677,n41SharedS10A5L5R253J101T3Kind0Row1679,n41SharedS10A5L5R253J101T3Kind0Row1680,n41SharedS10A5L5R253J101T3Kind0Row1681,n41SharedS10A5L5R253J101T3Kind0Row1682,n41SharedS10A5L5R253J101T3Kind0Row1685,n41SharedS10A5L5R253J101T3Kind0Row1686,n41SharedS10A5L5R253J101T3Kind0Row1688,n41SharedS10A5L5R253J101T3Kind0Row1689]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk64_eq : n41SharedS10A5L5R253J101T3Kind0Chunk64 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1674, 1675, 1676, 1677, 1679, 1680, 1681, 1682, 1685, 1686, 1688, 1689] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk64_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk64, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk64_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1674_sub : n41SharedS10A5L5R253J101T3Kind0Row1674 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1674_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1675_sub : n41SharedS10A5L5R253J101T3Kind0Row1675 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1675_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1676_sub : n41SharedS10A5L5R253J101T3Kind0Row1676 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1676_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1677_sub : n41SharedS10A5L5R253J101T3Kind0Row1677 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1677_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1679_sub : n41SharedS10A5L5R253J101T3Kind0Row1679 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1679_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1680_sub : n41SharedS10A5L5R253J101T3Kind0Row1680 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1680_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1681_sub : n41SharedS10A5L5R253J101T3Kind0Row1681 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1681_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1682_sub : n41SharedS10A5L5R253J101T3Kind0Row1682 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1682_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1685_sub : n41SharedS10A5L5R253J101T3Kind0Row1685 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1685_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1686_sub : n41SharedS10A5L5R253J101T3Kind0Row1686 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1686_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1688_sub : n41SharedS10A5L5R253J101T3Kind0Row1688 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1688_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1689_sub : n41SharedS10A5L5R253J101T3Kind0Row1689 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk64_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1689_sub
end ProofLab.Erdos1011N41
