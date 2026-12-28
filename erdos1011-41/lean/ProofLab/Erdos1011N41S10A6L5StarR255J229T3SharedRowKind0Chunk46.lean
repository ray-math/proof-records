import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1348 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1349 : Erdos1011Row := ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1351 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1352 : Erdos1011Row := ⟨[(46, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1355 : Erdos1011Row := ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1356 : Erdos1011Row := ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1358 : Erdos1011Row := ⟨[(14, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1359 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1360 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1362 : Erdos1011Row := ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1363 : Erdos1011Row := ⟨[(46, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1366 : Erdos1011Row := ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk46 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1348,n41SharedS10A6L5StarR255J229T3Kind0Row1349,n41SharedS10A6L5StarR255J229T3Kind0Row1351,n41SharedS10A6L5StarR255J229T3Kind0Row1352,n41SharedS10A6L5StarR255J229T3Kind0Row1355,n41SharedS10A6L5StarR255J229T3Kind0Row1356,n41SharedS10A6L5StarR255J229T3Kind0Row1358,n41SharedS10A6L5StarR255J229T3Kind0Row1359,n41SharedS10A6L5StarR255J229T3Kind0Row1360,n41SharedS10A6L5StarR255J229T3Kind0Row1362,n41SharedS10A6L5StarR255J229T3Kind0Row1363,n41SharedS10A6L5StarR255J229T3Kind0Row1366]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk46_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1348, 1349, 1351, 1352, 1355, 1356, 1358, 1359, 1360, 1362, 1363, 1366] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk46, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk46_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1348_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1348 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1348_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1349_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1349 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1349_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1351_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1351 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1351_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1352_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1352 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1352_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1355_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1355 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1355_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1356_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1356 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1356_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1358_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1358 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1358_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1359_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1359 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1359_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1360_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1360 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1360_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1362_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1362 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1362_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1363_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1363 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1363_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1366_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1366 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1366_sub
end ProofLab.Erdos1011N41
