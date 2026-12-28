import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1413 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1415 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1417 : Erdos1011Row := ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1418 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1419 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1421 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1423 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1424 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1426 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1428 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1432 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk49 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1413,n41SharedS10A6L5StarR255J229T3Kind0Row1415,n41SharedS10A6L5StarR255J229T3Kind0Row1417,n41SharedS10A6L5StarR255J229T3Kind0Row1418,n41SharedS10A6L5StarR255J229T3Kind0Row1419,n41SharedS10A6L5StarR255J229T3Kind0Row1421,n41SharedS10A6L5StarR255J229T3Kind0Row1423,n41SharedS10A6L5StarR255J229T3Kind0Row1424,n41SharedS10A6L5StarR255J229T3Kind0Row1426,n41SharedS10A6L5StarR255J229T3Kind0Row1428,n41SharedS10A6L5StarR255J229T3Kind0Row1432,n41SharedS10A6L5StarR255J229T3Kind0Row1433]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk49_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1413, 1415, 1417, 1418, 1419, 1421, 1423, 1424, 1426, 1428, 1432, 1433] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk49, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk49_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1413_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1413 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1413_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1415_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1415 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1415_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1417_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1417 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1417_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1418_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1418 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1418_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1419_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1419 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1419_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1421_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1421 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1421_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1423_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1423 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1423_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1424_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1424 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1424_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1426_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1426 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1426_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1428_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1428 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1428_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1432_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1432 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1432_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1433_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1433 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1433_sub
end ProofLab.Erdos1011N41
