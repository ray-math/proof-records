import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1618 : Erdos1011Row := ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1619 : Erdos1011Row := ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1622 : Erdos1011Row := ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1623 : Erdos1011Row := ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1629 : Erdos1011Row := ⟨[(69, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1635 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1638 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1640 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1641 : Erdos1011Row := ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1643 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1644 : Erdos1011Row := ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1645 : Erdos1011Row := ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk57 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1618,n41SharedS10A6L5StarR255J229T3Kind0Row1619,n41SharedS10A6L5StarR255J229T3Kind0Row1622,n41SharedS10A6L5StarR255J229T3Kind0Row1623,n41SharedS10A6L5StarR255J229T3Kind0Row1629,n41SharedS10A6L5StarR255J229T3Kind0Row1635,n41SharedS10A6L5StarR255J229T3Kind0Row1638,n41SharedS10A6L5StarR255J229T3Kind0Row1640,n41SharedS10A6L5StarR255J229T3Kind0Row1641,n41SharedS10A6L5StarR255J229T3Kind0Row1643,n41SharedS10A6L5StarR255J229T3Kind0Row1644,n41SharedS10A6L5StarR255J229T3Kind0Row1645]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk57_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1618, 1619, 1622, 1623, 1629, 1635, 1638, 1640, 1641, 1643, 1644, 1645] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk57, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk57_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1618_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1618 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1618_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1619_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1619 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1619_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1622_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1622 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1622_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1623_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1623 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1623_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1629_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1629 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1629_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1635_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1635 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1635_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1638_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1638 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1638_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1640_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1640 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1640_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1641_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1641 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1641_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1643_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1643 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1643_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1644_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1644 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1644_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1645_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1645 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1645_sub
end ProofLab.Erdos1011N41
