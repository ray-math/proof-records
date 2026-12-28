import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1456 : Erdos1011Row := ⟨[(27, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1457 : Erdos1011Row := ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1458 : Erdos1011Row := ⟨[(57, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1459 : Erdos1011Row := ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1464 : Erdos1011Row := ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1465 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1467 : Erdos1011Row := ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1468 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1469 : Erdos1011Row := ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1470 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1473 : Erdos1011Row := ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1475 : Erdos1011Row := ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk62 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1456,n41SharedS10A6L5StarR127J101T3Kind0Row1457,n41SharedS10A6L5StarR127J101T3Kind0Row1458,n41SharedS10A6L5StarR127J101T3Kind0Row1459,n41SharedS10A6L5StarR127J101T3Kind0Row1464,n41SharedS10A6L5StarR127J101T3Kind0Row1465,n41SharedS10A6L5StarR127J101T3Kind0Row1467,n41SharedS10A6L5StarR127J101T3Kind0Row1468,n41SharedS10A6L5StarR127J101T3Kind0Row1469,n41SharedS10A6L5StarR127J101T3Kind0Row1470,n41SharedS10A6L5StarR127J101T3Kind0Row1473,n41SharedS10A6L5StarR127J101T3Kind0Row1475]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk62_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1456, 1457, 1458, 1459, 1464, 1465, 1467, 1468, 1469, 1470, 1473, 1475] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk62, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk62_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1456_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1456 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1456_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1457_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1457 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1457_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1458_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1458 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1458_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1459_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1459 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1459_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1464_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1464 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1464_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1465_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1465 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1465_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1467_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1467 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1467_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1468_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1468 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1468_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1469_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1469 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1469_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1470_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1470 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1470_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1473_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1473 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1473_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1475_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1475 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1475_sub
end ProofLab.Erdos1011N41
