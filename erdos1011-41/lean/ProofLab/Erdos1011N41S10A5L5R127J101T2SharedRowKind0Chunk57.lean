import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1445 : Erdos1011Row := ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1446 : Erdos1011Row := ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1447 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1452 : Erdos1011Row := ⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1453 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1454 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1455 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1456 : Erdos1011Row := ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1457 : Erdos1011Row := ⟨[(57, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1458 : Erdos1011Row := ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1460 : Erdos1011Row := ⟨[(804, (1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1461 : Erdos1011Row := ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk57 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1445,n41SharedS10A5L5R127J101T2Kind0Row1446,n41SharedS10A5L5R127J101T2Kind0Row1447,n41SharedS10A5L5R127J101T2Kind0Row1452,n41SharedS10A5L5R127J101T2Kind0Row1453,n41SharedS10A5L5R127J101T2Kind0Row1454,n41SharedS10A5L5R127J101T2Kind0Row1455,n41SharedS10A5L5R127J101T2Kind0Row1456,n41SharedS10A5L5R127J101T2Kind0Row1457,n41SharedS10A5L5R127J101T2Kind0Row1458,n41SharedS10A5L5R127J101T2Kind0Row1460,n41SharedS10A5L5R127J101T2Kind0Row1461]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk57_eq : n41SharedS10A5L5R127J101T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1445, 1446, 1447, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1460, 1461] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk57_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk57, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk57_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1445_sub : n41SharedS10A5L5R127J101T2Kind0Row1445 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1445_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1446_sub : n41SharedS10A5L5R127J101T2Kind0Row1446 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1446_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1447_sub : n41SharedS10A5L5R127J101T2Kind0Row1447 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1447_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1452_sub : n41SharedS10A5L5R127J101T2Kind0Row1452 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1452_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1453_sub : n41SharedS10A5L5R127J101T2Kind0Row1453 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1453_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1454_sub : n41SharedS10A5L5R127J101T2Kind0Row1454 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1454_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1455_sub : n41SharedS10A5L5R127J101T2Kind0Row1455 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1455_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1456_sub : n41SharedS10A5L5R127J101T2Kind0Row1456 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1456_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1457_sub : n41SharedS10A5L5R127J101T2Kind0Row1457 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1457_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1458_sub : n41SharedS10A5L5R127J101T2Kind0Row1458 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1458_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1460_sub : n41SharedS10A5L5R127J101T2Kind0Row1460 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1460_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1461_sub : n41SharedS10A5L5R127J101T2Kind0Row1461 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1461_sub
end ProofLab.Erdos1011N41
