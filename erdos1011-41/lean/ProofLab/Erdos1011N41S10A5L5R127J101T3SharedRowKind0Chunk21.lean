import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row534 : Erdos1011Row := ⟨[(28, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row536 : Erdos1011Row := ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row538 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row539 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row540 : Erdos1011Row := ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row543 : Erdos1011Row := ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row544 : Erdos1011Row := ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row546 : Erdos1011Row := ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row548 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row553 : Erdos1011Row := ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row554 : Erdos1011Row := ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row559 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row534,n41SharedS10A5L5R127J101T3Kind0Row536,n41SharedS10A5L5R127J101T3Kind0Row538,n41SharedS10A5L5R127J101T3Kind0Row539,n41SharedS10A5L5R127J101T3Kind0Row540,n41SharedS10A5L5R127J101T3Kind0Row543,n41SharedS10A5L5R127J101T3Kind0Row544,n41SharedS10A5L5R127J101T3Kind0Row546,n41SharedS10A5L5R127J101T3Kind0Row548,n41SharedS10A5L5R127J101T3Kind0Row553,n41SharedS10A5L5R127J101T3Kind0Row554,n41SharedS10A5L5R127J101T3Kind0Row559]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk21_eq : n41SharedS10A5L5R127J101T3Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [534, 536, 538, 539, 540, 543, 544, 546, 548, 553, 554, 559] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk21, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row534_sub : n41SharedS10A5L5R127J101T3Kind0Row534 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row534_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row536_sub : n41SharedS10A5L5R127J101T3Kind0Row536 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row536_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row538_sub : n41SharedS10A5L5R127J101T3Kind0Row538 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row538_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row539_sub : n41SharedS10A5L5R127J101T3Kind0Row539 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row539_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row540_sub : n41SharedS10A5L5R127J101T3Kind0Row540 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row540_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row543_sub : n41SharedS10A5L5R127J101T3Kind0Row543 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row543_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row544_sub : n41SharedS10A5L5R127J101T3Kind0Row544 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row544_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row546_sub : n41SharedS10A5L5R127J101T3Kind0Row546 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row546_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row548_sub : n41SharedS10A5L5R127J101T3Kind0Row548 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row548_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row553_sub : n41SharedS10A5L5R127J101T3Kind0Row553 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row553_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row554_sub : n41SharedS10A5L5R127J101T3Kind0Row554 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row554_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row559_sub : n41SharedS10A5L5R127J101T3Kind0Row559 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row559_sub
end ProofLab.Erdos1011N41
