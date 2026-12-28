import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1321 : Erdos1011Row := ⟨[(29, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1322 : Erdos1011Row := ⟨[(79, (1 : Int)), (744, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1325 : Erdos1011Row := ⟨[(7, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1326 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1327 : Erdos1011Row := ⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1328 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1331 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1332 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1333 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1335 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1336 : Erdos1011Row := ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1337 : Erdos1011Row := ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1321,n41SharedS10A5L5R127J101T5Kind0Row1322,n41SharedS10A5L5R127J101T5Kind0Row1325,n41SharedS10A5L5R127J101T5Kind0Row1326,n41SharedS10A5L5R127J101T5Kind0Row1327,n41SharedS10A5L5R127J101T5Kind0Row1328,n41SharedS10A5L5R127J101T5Kind0Row1331,n41SharedS10A5L5R127J101T5Kind0Row1332,n41SharedS10A5L5R127J101T5Kind0Row1333,n41SharedS10A5L5R127J101T5Kind0Row1335,n41SharedS10A5L5R127J101T5Kind0Row1336,n41SharedS10A5L5R127J101T5Kind0Row1337]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk33_eq : n41SharedS10A5L5R127J101T5Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1321, 1322, 1325, 1326, 1327, 1328, 1331, 1332, 1333, 1335, 1336, 1337] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk33, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1321_sub : n41SharedS10A5L5R127J101T5Kind0Row1321 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1321_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1322_sub : n41SharedS10A5L5R127J101T5Kind0Row1322 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1322_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1325_sub : n41SharedS10A5L5R127J101T5Kind0Row1325 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1325_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1326_sub : n41SharedS10A5L5R127J101T5Kind0Row1326 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1326_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1327_sub : n41SharedS10A5L5R127J101T5Kind0Row1327 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1327_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1328_sub : n41SharedS10A5L5R127J101T5Kind0Row1328 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1328_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1331_sub : n41SharedS10A5L5R127J101T5Kind0Row1331 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1331_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1332_sub : n41SharedS10A5L5R127J101T5Kind0Row1332 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1332_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1333_sub : n41SharedS10A5L5R127J101T5Kind0Row1333 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1333_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1335_sub : n41SharedS10A5L5R127J101T5Kind0Row1335 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1335_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1336_sub : n41SharedS10A5L5R127J101T5Kind0Row1336 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1336_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1337_sub : n41SharedS10A5L5R127J101T5Kind0Row1337 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1337_sub
end ProofLab.Erdos1011N41
