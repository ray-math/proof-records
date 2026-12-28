import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1453 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1455 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1456 : Erdos1011Row := ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1462 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1466 : Erdos1011Row := ⟨[(7, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1467 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1469 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1472 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1476 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1480 : Erdos1011Row := ⟨[(27, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1481 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1482 : Erdos1011Row := ⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk38 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1453,n41SharedS10A5L5R127J101T5Kind0Row1455,n41SharedS10A5L5R127J101T5Kind0Row1456,n41SharedS10A5L5R127J101T5Kind0Row1462,n41SharedS10A5L5R127J101T5Kind0Row1466,n41SharedS10A5L5R127J101T5Kind0Row1467,n41SharedS10A5L5R127J101T5Kind0Row1469,n41SharedS10A5L5R127J101T5Kind0Row1472,n41SharedS10A5L5R127J101T5Kind0Row1476,n41SharedS10A5L5R127J101T5Kind0Row1480,n41SharedS10A5L5R127J101T5Kind0Row1481,n41SharedS10A5L5R127J101T5Kind0Row1482]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk38_eq : n41SharedS10A5L5R127J101T5Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1453, 1455, 1456, 1462, 1466, 1467, 1469, 1472, 1476, 1480, 1481, 1482] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk38_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk38, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk38_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1453_sub : n41SharedS10A5L5R127J101T5Kind0Row1453 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1453_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1455_sub : n41SharedS10A5L5R127J101T5Kind0Row1455 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1455_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1456_sub : n41SharedS10A5L5R127J101T5Kind0Row1456 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1456_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1462_sub : n41SharedS10A5L5R127J101T5Kind0Row1462 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1462_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1466_sub : n41SharedS10A5L5R127J101T5Kind0Row1466 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1466_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1467_sub : n41SharedS10A5L5R127J101T5Kind0Row1467 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1467_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1469_sub : n41SharedS10A5L5R127J101T5Kind0Row1469 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1469_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1472_sub : n41SharedS10A5L5R127J101T5Kind0Row1472 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1472_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1476_sub : n41SharedS10A5L5R127J101T5Kind0Row1476 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1476_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1480_sub : n41SharedS10A5L5R127J101T5Kind0Row1480 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1480_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1481_sub : n41SharedS10A5L5R127J101T5Kind0Row1481 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1481_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1482_sub : n41SharedS10A5L5R127J101T5Kind0Row1482 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1482_sub
end ProofLab.Erdos1011N41
