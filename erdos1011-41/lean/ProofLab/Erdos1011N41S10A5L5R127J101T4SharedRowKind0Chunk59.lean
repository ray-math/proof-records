import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1345 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1346 : Erdos1011Row := ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1347 : Erdos1011Row := ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1348 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1349 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1350 : Erdos1011Row := ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1351 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1353 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1355 : Erdos1011Row := ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1357 : Erdos1011Row := ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1359 : Erdos1011Row := ⟨[(760, (1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1361 : Erdos1011Row := ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk59 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1345,n41SharedS10A5L5R127J101T4Kind0Row1346,n41SharedS10A5L5R127J101T4Kind0Row1347,n41SharedS10A5L5R127J101T4Kind0Row1348,n41SharedS10A5L5R127J101T4Kind0Row1349,n41SharedS10A5L5R127J101T4Kind0Row1350,n41SharedS10A5L5R127J101T4Kind0Row1351,n41SharedS10A5L5R127J101T4Kind0Row1353,n41SharedS10A5L5R127J101T4Kind0Row1355,n41SharedS10A5L5R127J101T4Kind0Row1357,n41SharedS10A5L5R127J101T4Kind0Row1359,n41SharedS10A5L5R127J101T4Kind0Row1361]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk59_eq : n41SharedS10A5L5R127J101T4Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1345, 1346, 1347, 1348, 1349, 1350, 1351, 1353, 1355, 1357, 1359, 1361] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk59_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk59, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk59_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1345_sub : n41SharedS10A5L5R127J101T4Kind0Row1345 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1345_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1346_sub : n41SharedS10A5L5R127J101T4Kind0Row1346 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1346_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1347_sub : n41SharedS10A5L5R127J101T4Kind0Row1347 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1347_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1348_sub : n41SharedS10A5L5R127J101T4Kind0Row1348 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1348_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1349_sub : n41SharedS10A5L5R127J101T4Kind0Row1349 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1349_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1350_sub : n41SharedS10A5L5R127J101T4Kind0Row1350 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1350_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1351_sub : n41SharedS10A5L5R127J101T4Kind0Row1351 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1351_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1353_sub : n41SharedS10A5L5R127J101T4Kind0Row1353 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1353_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1355_sub : n41SharedS10A5L5R127J101T4Kind0Row1355 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1355_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1357_sub : n41SharedS10A5L5R127J101T4Kind0Row1357 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1357_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1359_sub : n41SharedS10A5L5R127J101T4Kind0Row1359 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1359_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1361_sub : n41SharedS10A5L5R127J101T4Kind0Row1361 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1361_sub
end ProofLab.Erdos1011N41
