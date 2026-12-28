import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1539 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1542 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1543 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1546 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1553 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1559 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1562 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1564 : Erdos1011Row := ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1565 : Erdos1011Row := ⟨[(79, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1567 : Erdos1011Row := ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1568 : Erdos1011Row := ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1571 : Erdos1011Row := ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk54 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1539,n41SharedS10A6L5StarR255J229T3Kind0Row1542,n41SharedS10A6L5StarR255J229T3Kind0Row1543,n41SharedS10A6L5StarR255J229T3Kind0Row1546,n41SharedS10A6L5StarR255J229T3Kind0Row1553,n41SharedS10A6L5StarR255J229T3Kind0Row1559,n41SharedS10A6L5StarR255J229T3Kind0Row1562,n41SharedS10A6L5StarR255J229T3Kind0Row1564,n41SharedS10A6L5StarR255J229T3Kind0Row1565,n41SharedS10A6L5StarR255J229T3Kind0Row1567,n41SharedS10A6L5StarR255J229T3Kind0Row1568,n41SharedS10A6L5StarR255J229T3Kind0Row1571]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk54_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1539, 1542, 1543, 1546, 1553, 1559, 1562, 1564, 1565, 1567, 1568, 1571] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk54, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk54_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1539_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1539 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1539_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1542_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1542 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1542_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1543_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1543 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1543_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1546_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1546 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1546_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1553_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1553 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1553_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1559_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1559 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1559_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1562_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1562 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1562_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1564_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1564 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1564_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1565_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1565 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1565_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1567_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1567 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1567_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1568_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1568 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1568_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1571_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1571 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1571_sub
end ProofLab.Erdos1011N41
