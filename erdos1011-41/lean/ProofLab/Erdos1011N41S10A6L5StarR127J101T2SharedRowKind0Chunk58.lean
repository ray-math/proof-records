import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1374 : Erdos1011Row := ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1375 : Erdos1011Row := ⟨[(49, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1377 : Erdos1011Row := ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1378 : Erdos1011Row := ⟨[(69, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1379 : Erdos1011Row := ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1380 : Erdos1011Row := ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1381 : Erdos1011Row := ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1382 : Erdos1011Row := ⟨[(7, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1383 : Erdos1011Row := ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1384 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1385 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1386 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk58 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1374,n41SharedS10A6L5StarR127J101T2Kind0Row1375,n41SharedS10A6L5StarR127J101T2Kind0Row1377,n41SharedS10A6L5StarR127J101T2Kind0Row1378,n41SharedS10A6L5StarR127J101T2Kind0Row1379,n41SharedS10A6L5StarR127J101T2Kind0Row1380,n41SharedS10A6L5StarR127J101T2Kind0Row1381,n41SharedS10A6L5StarR127J101T2Kind0Row1382,n41SharedS10A6L5StarR127J101T2Kind0Row1383,n41SharedS10A6L5StarR127J101T2Kind0Row1384,n41SharedS10A6L5StarR127J101T2Kind0Row1385,n41SharedS10A6L5StarR127J101T2Kind0Row1386]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk58_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1374, 1375, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk58, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk58_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1374_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1374 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1374_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1375_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1375 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1375_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1377_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1377 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1377_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1378_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1378 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1378_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1379_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1379 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1379_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1380_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1380 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1380_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1381_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1381 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1381_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1382_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1382 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1382_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1383_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1383 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1383_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1384_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1384 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1384_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1385_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1385 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1385_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1386_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1386 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1386_sub
end ProofLab.Erdos1011N41
