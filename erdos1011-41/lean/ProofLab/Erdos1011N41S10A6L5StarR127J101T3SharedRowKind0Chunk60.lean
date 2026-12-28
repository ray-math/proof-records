import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1425 : Erdos1011Row := ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1426 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1427 : Erdos1011Row := ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1428 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1429 : Erdos1011Row := ⟨[(760, (1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1431 : Erdos1011Row := ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1432 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1434 : Erdos1011Row := ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1435 : Erdos1011Row := ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1436 : Erdos1011Row := ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1437 : Erdos1011Row := ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1425,n41SharedS10A6L5StarR127J101T3Kind0Row1426,n41SharedS10A6L5StarR127J101T3Kind0Row1427,n41SharedS10A6L5StarR127J101T3Kind0Row1428,n41SharedS10A6L5StarR127J101T3Kind0Row1429,n41SharedS10A6L5StarR127J101T3Kind0Row1431,n41SharedS10A6L5StarR127J101T3Kind0Row1432,n41SharedS10A6L5StarR127J101T3Kind0Row1433,n41SharedS10A6L5StarR127J101T3Kind0Row1434,n41SharedS10A6L5StarR127J101T3Kind0Row1435,n41SharedS10A6L5StarR127J101T3Kind0Row1436,n41SharedS10A6L5StarR127J101T3Kind0Row1437]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk60_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1425, 1426, 1427, 1428, 1429, 1431, 1432, 1433, 1434, 1435, 1436, 1437] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk60, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1425_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1425 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1425_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1426_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1426 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1426_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1427_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1427 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1427_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1428_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1428 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1428_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1429_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1429 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1429_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1431_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1431 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1431_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1432_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1432 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1432_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1433_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1433 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1433_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1434_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1434 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1434_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1435_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1435 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1435_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1436_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1436 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1436_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1437_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1437 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1437_sub
end ProofLab.Erdos1011N41
