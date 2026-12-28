import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1533 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1537 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1538 : Erdos1011Row := ⟨[(67, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1539 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1542 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1546 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1551 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1553 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1558 : Erdos1011Row := ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1559 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1561 : Erdos1011Row := ⟨[(27, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1562 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk45 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1533,n41SharedS10A6L5StarR127J101T4Kind0Row1537,n41SharedS10A6L5StarR127J101T4Kind0Row1538,n41SharedS10A6L5StarR127J101T4Kind0Row1539,n41SharedS10A6L5StarR127J101T4Kind0Row1542,n41SharedS10A6L5StarR127J101T4Kind0Row1546,n41SharedS10A6L5StarR127J101T4Kind0Row1551,n41SharedS10A6L5StarR127J101T4Kind0Row1553,n41SharedS10A6L5StarR127J101T4Kind0Row1558,n41SharedS10A6L5StarR127J101T4Kind0Row1559,n41SharedS10A6L5StarR127J101T4Kind0Row1561,n41SharedS10A6L5StarR127J101T4Kind0Row1562]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk45_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1533, 1537, 1538, 1539, 1542, 1546, 1551, 1553, 1558, 1559, 1561, 1562] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk45, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk45_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1533_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1533 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1533_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1537_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1537 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1537_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1538_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1538_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1539_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1539 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1539_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1542_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1542 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1542_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1546_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1546 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1546_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1551_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1551 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1551_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1553_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1553 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1553_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1558_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1558 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1558_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1559_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1559 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1559_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1561_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1561 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1561_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1562_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1562 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1562_sub
end ProofLab.Erdos1011N41
