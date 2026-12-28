import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1402 : Erdos1011Row := ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1403 : Erdos1011Row := ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1404 : Erdos1011Row := ⟨[(749, (1 : Int)), (3, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1405 : Erdos1011Row := ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1406 : Erdos1011Row := ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1407 : Erdos1011Row := ⟨[(9, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1408 : Erdos1011Row := ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1409 : Erdos1011Row := ⟨[(39, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1410 : Erdos1011Row := ⟨[(79, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1411 : Erdos1011Row := ⟨[(750, (1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (37, (-1 : Int)), (39, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1413 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1414 : Erdos1011Row := ⟨[(19, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1402,n41SharedS10A6L5StarR127J101T2Kind0Row1403,n41SharedS10A6L5StarR127J101T2Kind0Row1404,n41SharedS10A6L5StarR127J101T2Kind0Row1405,n41SharedS10A6L5StarR127J101T2Kind0Row1406,n41SharedS10A6L5StarR127J101T2Kind0Row1407,n41SharedS10A6L5StarR127J101T2Kind0Row1408,n41SharedS10A6L5StarR127J101T2Kind0Row1409,n41SharedS10A6L5StarR127J101T2Kind0Row1410,n41SharedS10A6L5StarR127J101T2Kind0Row1411,n41SharedS10A6L5StarR127J101T2Kind0Row1413,n41SharedS10A6L5StarR127J101T2Kind0Row1414]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk60_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1402, 1403, 1404, 1405, 1406, 1407, 1408, 1409, 1410, 1411, 1413, 1414] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk60, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1402_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1402 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1402_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1403_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1403 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1403_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1404_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1404 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1404_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1405_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1405 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1405_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1406_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1406 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1406_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1407_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1407 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1407_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1408_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1408 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1408_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1409_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1409 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1409_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1410_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1410 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1410_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1411_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1411 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1411_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1413_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1413 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1413_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1414_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1414 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1414_sub
end ProofLab.Erdos1011N41
