import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1549 : Erdos1011Row := ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1550 : Erdos1011Row := ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1556 : Erdos1011Row := ⟨[(57, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1557 : Erdos1011Row := ⟨[(59, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1558 : Erdos1011Row := ⟨[(67, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1559 : Erdos1011Row := ⟨[(69, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1564 : Erdos1011Row := ⟨[(7, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1565 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1567 : Erdos1011Row := ⟨[(57, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1568 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1569 : Erdos1011Row := ⟨[(67, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1570 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1549,n41SharedS10A5L5R127J101T5Kind0Row1550,n41SharedS10A5L5R127J101T5Kind0Row1556,n41SharedS10A5L5R127J101T5Kind0Row1557,n41SharedS10A5L5R127J101T5Kind0Row1558,n41SharedS10A5L5R127J101T5Kind0Row1559,n41SharedS10A5L5R127J101T5Kind0Row1564,n41SharedS10A5L5R127J101T5Kind0Row1565,n41SharedS10A5L5R127J101T5Kind0Row1567,n41SharedS10A5L5R127J101T5Kind0Row1568,n41SharedS10A5L5R127J101T5Kind0Row1569,n41SharedS10A5L5R127J101T5Kind0Row1570]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk41_eq : n41SharedS10A5L5R127J101T5Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1549, 1550, 1556, 1557, 1558, 1559, 1564, 1565, 1567, 1568, 1569, 1570] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk41, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1549_sub : n41SharedS10A5L5R127J101T5Kind0Row1549 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1549_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1550_sub : n41SharedS10A5L5R127J101T5Kind0Row1550 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1550_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1556_sub : n41SharedS10A5L5R127J101T5Kind0Row1556 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1556_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1557_sub : n41SharedS10A5L5R127J101T5Kind0Row1557 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1557_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1558_sub : n41SharedS10A5L5R127J101T5Kind0Row1558 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1558_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1559_sub : n41SharedS10A5L5R127J101T5Kind0Row1559 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1559_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1564_sub : n41SharedS10A5L5R127J101T5Kind0Row1564 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1564_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1565_sub : n41SharedS10A5L5R127J101T5Kind0Row1565 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1565_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1567_sub : n41SharedS10A5L5R127J101T5Kind0Row1567 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1567_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1568_sub : n41SharedS10A5L5R127J101T5Kind0Row1568 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1568_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1569_sub : n41SharedS10A5L5R127J101T5Kind0Row1569 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1569_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1570_sub : n41SharedS10A5L5R127J101T5Kind0Row1570 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1570_sub
end ProofLab.Erdos1011N41
