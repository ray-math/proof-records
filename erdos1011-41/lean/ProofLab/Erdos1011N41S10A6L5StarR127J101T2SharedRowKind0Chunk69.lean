import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1544 : Erdos1011Row := ⟨[(19, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1545 : Erdos1011Row := ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1546 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1550 : Erdos1011Row := ⟨[(27, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1551 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1552 : Erdos1011Row := ⟨[(67, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1553 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1558 : Erdos1011Row := ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1559 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1561 : Erdos1011Row := ⟨[(27, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1562 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1563 : Erdos1011Row := ⟨[(67, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk69 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1544,n41SharedS10A6L5StarR127J101T2Kind0Row1545,n41SharedS10A6L5StarR127J101T2Kind0Row1546,n41SharedS10A6L5StarR127J101T2Kind0Row1550,n41SharedS10A6L5StarR127J101T2Kind0Row1551,n41SharedS10A6L5StarR127J101T2Kind0Row1552,n41SharedS10A6L5StarR127J101T2Kind0Row1553,n41SharedS10A6L5StarR127J101T2Kind0Row1558,n41SharedS10A6L5StarR127J101T2Kind0Row1559,n41SharedS10A6L5StarR127J101T2Kind0Row1561,n41SharedS10A6L5StarR127J101T2Kind0Row1562,n41SharedS10A6L5StarR127J101T2Kind0Row1563]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk69_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk69 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1544, 1545, 1546, 1550, 1551, 1552, 1553, 1558, 1559, 1561, 1562, 1563] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk69, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk69_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1544_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1544 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1544_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1545_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1545 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1545_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1546_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1546 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1546_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1550_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1550 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1550_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1551_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1551 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1551_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1552_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1552 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1552_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1553_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1553 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1553_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1558_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1558 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1558_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1559_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1559 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1559_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1561_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1561 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1561_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1562_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1562 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1562_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1563_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1563 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1563_sub
end ProofLab.Erdos1011N41
