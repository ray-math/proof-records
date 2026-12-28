import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1346 : Erdos1011Row := ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1347 : Erdos1011Row := ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1348 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1349 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1350 : Erdos1011Row := ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1351 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1353 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1357 : Erdos1011Row := ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1361 : Erdos1011Row := ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1362 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1363 : Erdos1011Row := ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1364 : Erdos1011Row := ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1346,n41SharedS10A5L5R127J101T2Kind0Row1347,n41SharedS10A5L5R127J101T2Kind0Row1348,n41SharedS10A5L5R127J101T2Kind0Row1349,n41SharedS10A5L5R127J101T2Kind0Row1350,n41SharedS10A5L5R127J101T2Kind0Row1351,n41SharedS10A5L5R127J101T2Kind0Row1353,n41SharedS10A5L5R127J101T2Kind0Row1357,n41SharedS10A5L5R127J101T2Kind0Row1361,n41SharedS10A5L5R127J101T2Kind0Row1362,n41SharedS10A5L5R127J101T2Kind0Row1363,n41SharedS10A5L5R127J101T2Kind0Row1364]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk52_eq : n41SharedS10A5L5R127J101T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1346, 1347, 1348, 1349, 1350, 1351, 1353, 1357, 1361, 1362, 1363, 1364] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk52, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1346_sub : n41SharedS10A5L5R127J101T2Kind0Row1346 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1346_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1347_sub : n41SharedS10A5L5R127J101T2Kind0Row1347 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1347_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1348_sub : n41SharedS10A5L5R127J101T2Kind0Row1348 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1348_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1349_sub : n41SharedS10A5L5R127J101T2Kind0Row1349 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1349_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1350_sub : n41SharedS10A5L5R127J101T2Kind0Row1350 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1350_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1351_sub : n41SharedS10A5L5R127J101T2Kind0Row1351 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1351_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1353_sub : n41SharedS10A5L5R127J101T2Kind0Row1353 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1353_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1357_sub : n41SharedS10A5L5R127J101T2Kind0Row1357 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1357_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1361_sub : n41SharedS10A5L5R127J101T2Kind0Row1361 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1361_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1362_sub : n41SharedS10A5L5R127J101T2Kind0Row1362 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1362_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1363_sub : n41SharedS10A5L5R127J101T2Kind0Row1363 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1363_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1364_sub : n41SharedS10A5L5R127J101T2Kind0Row1364 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1364_sub
end ProofLab.Erdos1011N41
