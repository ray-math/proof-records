import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1377 : Erdos1011Row := ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1390 : Erdos1011Row := ⟨[(748, (1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1391 : Erdos1011Row := ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1392 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1395 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1398 : Erdos1011Row := ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1399 : Erdos1011Row := ⟨[(39, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1403 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1405 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1406 : Erdos1011Row := ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1408 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1409 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1377,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1390,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1391,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1392,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1395,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1398,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1399,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1403,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1405,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1406,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1408,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1409]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1377, 1390, 1391, 1392, 1395, 1398, 1399, 1403, 1405, 1406, 1408, 1409] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1377_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1377 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1377_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1390_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1390 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1390_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1391_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1391 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1391_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1392_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1392 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1392_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1395_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1395 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1395_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1398_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1398 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1398_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1399_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1399 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1399_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1403_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1403 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1403_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1405_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1405 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1405_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1406_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1406 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1406_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1408_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1408 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1408_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1409_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1409 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1409_sub
end ProofLab.Erdos1011N41
