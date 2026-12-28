import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1517 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1523 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1524 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1525 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1528 : Erdos1011Row := ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1537 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1542 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1543 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1551 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1559 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1562 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1564 : Erdos1011Row := ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk45 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1517,n41SharedS10A6L5StarR255J229T4Kind0Row1523,n41SharedS10A6L5StarR255J229T4Kind0Row1524,n41SharedS10A6L5StarR255J229T4Kind0Row1525,n41SharedS10A6L5StarR255J229T4Kind0Row1528,n41SharedS10A6L5StarR255J229T4Kind0Row1537,n41SharedS10A6L5StarR255J229T4Kind0Row1542,n41SharedS10A6L5StarR255J229T4Kind0Row1543,n41SharedS10A6L5StarR255J229T4Kind0Row1551,n41SharedS10A6L5StarR255J229T4Kind0Row1559,n41SharedS10A6L5StarR255J229T4Kind0Row1562,n41SharedS10A6L5StarR255J229T4Kind0Row1564]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk45_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1517, 1523, 1524, 1525, 1528, 1537, 1542, 1543, 1551, 1559, 1562, 1564] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk45, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk45_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1517_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1517 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1517_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1523_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1523 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1523_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1524_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1524 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1524_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1525_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1525 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1525_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1528_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1528 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1528_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1537_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1537 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1537_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1542_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1542 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1542_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1543_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1543 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1543_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1551_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1551 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1551_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1559_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1559 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1559_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1562_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1562 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1562_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1564_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1564 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1564_sub
end ProofLab.Erdos1011N41
