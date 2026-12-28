import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row511 : Erdos1011Row := ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row512 : Erdos1011Row := ⟨[(67, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row517 : Erdos1011Row := ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row520 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row522 : Erdos1011Row := ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row523 : Erdos1011Row := ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row533 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row538 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row539 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row542 : Erdos1011Row := ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row543 : Erdos1011Row := ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row544 : Erdos1011Row := ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk17 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row511,n41SharedS10A5L5R253J101T3Kind0Row512,n41SharedS10A5L5R253J101T3Kind0Row517,n41SharedS10A5L5R253J101T3Kind0Row520,n41SharedS10A5L5R253J101T3Kind0Row522,n41SharedS10A5L5R253J101T3Kind0Row523,n41SharedS10A5L5R253J101T3Kind0Row533,n41SharedS10A5L5R253J101T3Kind0Row538,n41SharedS10A5L5R253J101T3Kind0Row539,n41SharedS10A5L5R253J101T3Kind0Row542,n41SharedS10A5L5R253J101T3Kind0Row543,n41SharedS10A5L5R253J101T3Kind0Row544]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk17_eq : n41SharedS10A5L5R253J101T3Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [511, 512, 517, 520, 522, 523, 533, 538, 539, 542, 543, 544] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk17_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk17, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row511_sub : n41SharedS10A5L5R253J101T3Kind0Row511 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row511_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row512_sub : n41SharedS10A5L5R253J101T3Kind0Row512 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row512_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row517_sub : n41SharedS10A5L5R253J101T3Kind0Row517 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row517_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row520_sub : n41SharedS10A5L5R253J101T3Kind0Row520 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row520_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row522_sub : n41SharedS10A5L5R253J101T3Kind0Row522 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row522_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row523_sub : n41SharedS10A5L5R253J101T3Kind0Row523 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row523_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row533_sub : n41SharedS10A5L5R253J101T3Kind0Row533 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row533_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row538_sub : n41SharedS10A5L5R253J101T3Kind0Row538 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row538_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row539_sub : n41SharedS10A5L5R253J101T3Kind0Row539 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row539_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row542_sub : n41SharedS10A5L5R253J101T3Kind0Row542 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row542_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row543_sub : n41SharedS10A5L5R253J101T3Kind0Row543 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row543_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row544_sub : n41SharedS10A5L5R253J101T3Kind0Row544 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row544_sub
end ProofLab.Erdos1011N41
