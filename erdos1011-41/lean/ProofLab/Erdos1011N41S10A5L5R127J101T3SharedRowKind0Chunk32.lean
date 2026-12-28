import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row782 : Erdos1011Row := ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row785 : Erdos1011Row := ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row786 : Erdos1011Row := ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row787 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row789 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row790 : Erdos1011Row := ⟨[(7, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row791 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row803 : Erdos1011Row := ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row804 : Erdos1011Row := ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row805 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row807 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row810 : Erdos1011Row := ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk32 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row782,n41SharedS10A5L5R127J101T3Kind0Row785,n41SharedS10A5L5R127J101T3Kind0Row786,n41SharedS10A5L5R127J101T3Kind0Row787,n41SharedS10A5L5R127J101T3Kind0Row789,n41SharedS10A5L5R127J101T3Kind0Row790,n41SharedS10A5L5R127J101T3Kind0Row791,n41SharedS10A5L5R127J101T3Kind0Row803,n41SharedS10A5L5R127J101T3Kind0Row804,n41SharedS10A5L5R127J101T3Kind0Row805,n41SharedS10A5L5R127J101T3Kind0Row807,n41SharedS10A5L5R127J101T3Kind0Row810]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk32_eq : n41SharedS10A5L5R127J101T3Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [782, 785, 786, 787, 789, 790, 791, 803, 804, 805, 807, 810] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk32_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk32, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk32_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row782_sub : n41SharedS10A5L5R127J101T3Kind0Row782 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row782_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row785_sub : n41SharedS10A5L5R127J101T3Kind0Row785 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row785_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row786_sub : n41SharedS10A5L5R127J101T3Kind0Row786 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row786_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row787_sub : n41SharedS10A5L5R127J101T3Kind0Row787 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row787_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row789_sub : n41SharedS10A5L5R127J101T3Kind0Row789 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row789_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row790_sub : n41SharedS10A5L5R127J101T3Kind0Row790 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row790_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row791_sub : n41SharedS10A5L5R127J101T3Kind0Row791 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row791_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row803_sub : n41SharedS10A5L5R127J101T3Kind0Row803 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row803_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row804_sub : n41SharedS10A5L5R127J101T3Kind0Row804 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row804_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row805_sub : n41SharedS10A5L5R127J101T3Kind0Row805 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row805_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row807_sub : n41SharedS10A5L5R127J101T3Kind0Row807 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row807_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row810_sub : n41SharedS10A5L5R127J101T3Kind0Row810 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row810_sub
end ProofLab.Erdos1011N41
