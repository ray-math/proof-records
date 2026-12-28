import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1538 : Erdos1011Row := ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1540 : Erdos1011Row := ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1546 : Erdos1011Row := ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1549 : Erdos1011Row := ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1551 : Erdos1011Row := ⟨[(67, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1556 : Erdos1011Row := ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1558 : Erdos1011Row := ⟨[(67, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1564 : Erdos1011Row := ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1565 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1567 : Erdos1011Row := ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1568 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1569 : Erdos1011Row := ⟨[(67, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1538,n41SharedS10A5L5R253J101T4Kind0Row1540,n41SharedS10A5L5R253J101T4Kind0Row1546,n41SharedS10A5L5R253J101T4Kind0Row1549,n41SharedS10A5L5R253J101T4Kind0Row1551,n41SharedS10A5L5R253J101T4Kind0Row1556,n41SharedS10A5L5R253J101T4Kind0Row1558,n41SharedS10A5L5R253J101T4Kind0Row1564,n41SharedS10A5L5R253J101T4Kind0Row1565,n41SharedS10A5L5R253J101T4Kind0Row1567,n41SharedS10A5L5R253J101T4Kind0Row1568,n41SharedS10A5L5R253J101T4Kind0Row1569]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk41_eq : n41SharedS10A5L5R253J101T4Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1538, 1540, 1546, 1549, 1551, 1556, 1558, 1564, 1565, 1567, 1568, 1569] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk41, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1538_sub : n41SharedS10A5L5R253J101T4Kind0Row1538 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1538_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1540_sub : n41SharedS10A5L5R253J101T4Kind0Row1540 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1540_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1546_sub : n41SharedS10A5L5R253J101T4Kind0Row1546 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1546_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1549_sub : n41SharedS10A5L5R253J101T4Kind0Row1549 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1549_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1551_sub : n41SharedS10A5L5R253J101T4Kind0Row1551 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1551_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1556_sub : n41SharedS10A5L5R253J101T4Kind0Row1556 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1556_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1558_sub : n41SharedS10A5L5R253J101T4Kind0Row1558 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1558_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1564_sub : n41SharedS10A5L5R253J101T4Kind0Row1564 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1564_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1565_sub : n41SharedS10A5L5R253J101T4Kind0Row1565 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1565_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1567_sub : n41SharedS10A5L5R253J101T4Kind0Row1567 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1567_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1568_sub : n41SharedS10A5L5R253J101T4Kind0Row1568 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1568_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1569_sub : n41SharedS10A5L5R253J101T4Kind0Row1569 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1569_sub
end ProofLab.Erdos1011N41
