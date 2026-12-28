import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1415 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1416 : Erdos1011Row := ⟨[(39, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1417 : Erdos1011Row := ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1418 : Erdos1011Row := ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1419 : Erdos1011Row := ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1420 : Erdos1011Row := ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1421 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1422 : Erdos1011Row := ⟨[(758, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1423 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1424 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1425 : Erdos1011Row := ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1426 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk61 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1415,n41SharedS10A6L5StarR127J101T2Kind0Row1416,n41SharedS10A6L5StarR127J101T2Kind0Row1417,n41SharedS10A6L5StarR127J101T2Kind0Row1418,n41SharedS10A6L5StarR127J101T2Kind0Row1419,n41SharedS10A6L5StarR127J101T2Kind0Row1420,n41SharedS10A6L5StarR127J101T2Kind0Row1421,n41SharedS10A6L5StarR127J101T2Kind0Row1422,n41SharedS10A6L5StarR127J101T2Kind0Row1423,n41SharedS10A6L5StarR127J101T2Kind0Row1424,n41SharedS10A6L5StarR127J101T2Kind0Row1425,n41SharedS10A6L5StarR127J101T2Kind0Row1426]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk61_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1415, 1416, 1417, 1418, 1419, 1420, 1421, 1422, 1423, 1424, 1425, 1426] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk61, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk61_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1415_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1415 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1415_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1416_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1416 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1416_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1417_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1417 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1417_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1418_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1418 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1418_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1419_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1419 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1419_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1420_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1420 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1420_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1421_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1421 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1421_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1422_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1422 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1422_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1423_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1423 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1423_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1424_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1424 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1424_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1425_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1425 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1425_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1426_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1426 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1426_sub
end ProofLab.Erdos1011N41
