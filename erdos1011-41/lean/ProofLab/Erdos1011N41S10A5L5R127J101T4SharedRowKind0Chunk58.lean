import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1326 : Erdos1011Row := ⟨[(9, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1327 : Erdos1011Row := ⟨[(27, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1328 : Erdos1011Row := ⟨[(29, (1 : Int)), (745, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1330 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1331 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1332 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1333 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1335 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1337 : Erdos1011Row := ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1341 : Erdos1011Row := ⟨[(750, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1343 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1344 : Erdos1011Row := ⟨[(19, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk58 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1326,n41SharedS10A5L5R127J101T4Kind0Row1327,n41SharedS10A5L5R127J101T4Kind0Row1328,n41SharedS10A5L5R127J101T4Kind0Row1330,n41SharedS10A5L5R127J101T4Kind0Row1331,n41SharedS10A5L5R127J101T4Kind0Row1332,n41SharedS10A5L5R127J101T4Kind0Row1333,n41SharedS10A5L5R127J101T4Kind0Row1335,n41SharedS10A5L5R127J101T4Kind0Row1337,n41SharedS10A5L5R127J101T4Kind0Row1341,n41SharedS10A5L5R127J101T4Kind0Row1343,n41SharedS10A5L5R127J101T4Kind0Row1344]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk58_eq : n41SharedS10A5L5R127J101T4Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1326, 1327, 1328, 1330, 1331, 1332, 1333, 1335, 1337, 1341, 1343, 1344] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk58_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk58, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk58_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1326_sub : n41SharedS10A5L5R127J101T4Kind0Row1326 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1326_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1327_sub : n41SharedS10A5L5R127J101T4Kind0Row1327 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1327_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1328_sub : n41SharedS10A5L5R127J101T4Kind0Row1328 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1328_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1330_sub : n41SharedS10A5L5R127J101T4Kind0Row1330 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1330_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1331_sub : n41SharedS10A5L5R127J101T4Kind0Row1331 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1331_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1332_sub : n41SharedS10A5L5R127J101T4Kind0Row1332 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1332_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1333_sub : n41SharedS10A5L5R127J101T4Kind0Row1333 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1333_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1335_sub : n41SharedS10A5L5R127J101T4Kind0Row1335 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1335_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1337_sub : n41SharedS10A5L5R127J101T4Kind0Row1337 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1337_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1341_sub : n41SharedS10A5L5R127J101T4Kind0Row1341 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1341_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1343_sub : n41SharedS10A5L5R127J101T4Kind0Row1343 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1343_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1344_sub : n41SharedS10A5L5R127J101T4Kind0Row1344 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1344_sub
end ProofLab.Erdos1011N41
