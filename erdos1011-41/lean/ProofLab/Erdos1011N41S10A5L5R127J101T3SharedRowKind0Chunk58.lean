import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1331 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1332 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1333 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1335 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1336 : Erdos1011Row := ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1337 : Erdos1011Row := ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1341 : Erdos1011Row := ⟨[(750, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1343 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1344 : Erdos1011Row := ⟨[(19, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1345 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1348 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1349 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk58 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1331,n41SharedS10A5L5R127J101T3Kind0Row1332,n41SharedS10A5L5R127J101T3Kind0Row1333,n41SharedS10A5L5R127J101T3Kind0Row1335,n41SharedS10A5L5R127J101T3Kind0Row1336,n41SharedS10A5L5R127J101T3Kind0Row1337,n41SharedS10A5L5R127J101T3Kind0Row1341,n41SharedS10A5L5R127J101T3Kind0Row1343,n41SharedS10A5L5R127J101T3Kind0Row1344,n41SharedS10A5L5R127J101T3Kind0Row1345,n41SharedS10A5L5R127J101T3Kind0Row1348,n41SharedS10A5L5R127J101T3Kind0Row1349]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk58_eq : n41SharedS10A5L5R127J101T3Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1331, 1332, 1333, 1335, 1336, 1337, 1341, 1343, 1344, 1345, 1348, 1349] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk58_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk58, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk58_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1331_sub : n41SharedS10A5L5R127J101T3Kind0Row1331 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1331_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1332_sub : n41SharedS10A5L5R127J101T3Kind0Row1332 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1332_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1333_sub : n41SharedS10A5L5R127J101T3Kind0Row1333 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1333_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1335_sub : n41SharedS10A5L5R127J101T3Kind0Row1335 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1335_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1336_sub : n41SharedS10A5L5R127J101T3Kind0Row1336 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1336_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1337_sub : n41SharedS10A5L5R127J101T3Kind0Row1337 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1337_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1341_sub : n41SharedS10A5L5R127J101T3Kind0Row1341 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1341_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1343_sub : n41SharedS10A5L5R127J101T3Kind0Row1343 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1343_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1344_sub : n41SharedS10A5L5R127J101T3Kind0Row1344 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1344_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1345_sub : n41SharedS10A5L5R127J101T3Kind0Row1345 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1345_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1348_sub : n41SharedS10A5L5R127J101T3Kind0Row1348 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1348_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1349_sub : n41SharedS10A5L5R127J101T3Kind0Row1349 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1349_sub
end ProofLab.Erdos1011N41
