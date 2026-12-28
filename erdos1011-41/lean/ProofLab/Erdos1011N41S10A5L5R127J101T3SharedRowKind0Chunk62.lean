import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1418 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1422 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1425 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1428 : Erdos1011Row := ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1429 : Erdos1011Row := ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1432 : Erdos1011Row := ⟨[(45, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1434 : Erdos1011Row := ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1435 : Erdos1011Row := ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1436 : Erdos1011Row := ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1439 : Erdos1011Row := ⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1440 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk62 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1418,n41SharedS10A5L5R127J101T3Kind0Row1422,n41SharedS10A5L5R127J101T3Kind0Row1425,n41SharedS10A5L5R127J101T3Kind0Row1428,n41SharedS10A5L5R127J101T3Kind0Row1429,n41SharedS10A5L5R127J101T3Kind0Row1432,n41SharedS10A5L5R127J101T3Kind0Row1433,n41SharedS10A5L5R127J101T3Kind0Row1434,n41SharedS10A5L5R127J101T3Kind0Row1435,n41SharedS10A5L5R127J101T3Kind0Row1436,n41SharedS10A5L5R127J101T3Kind0Row1439,n41SharedS10A5L5R127J101T3Kind0Row1440]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk62_eq : n41SharedS10A5L5R127J101T3Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1418, 1422, 1425, 1428, 1429, 1432, 1433, 1434, 1435, 1436, 1439, 1440] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk62_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk62, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk62_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1418_sub : n41SharedS10A5L5R127J101T3Kind0Row1418 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1418_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1422_sub : n41SharedS10A5L5R127J101T3Kind0Row1422 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1422_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1425_sub : n41SharedS10A5L5R127J101T3Kind0Row1425 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1425_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1428_sub : n41SharedS10A5L5R127J101T3Kind0Row1428 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1428_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1429_sub : n41SharedS10A5L5R127J101T3Kind0Row1429 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1429_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1432_sub : n41SharedS10A5L5R127J101T3Kind0Row1432 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1432_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1433_sub : n41SharedS10A5L5R127J101T3Kind0Row1433 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1433_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1434_sub : n41SharedS10A5L5R127J101T3Kind0Row1434 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1434_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1435_sub : n41SharedS10A5L5R127J101T3Kind0Row1435 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1435_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1436_sub : n41SharedS10A5L5R127J101T3Kind0Row1436 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1436_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1439_sub : n41SharedS10A5L5R127J101T3Kind0Row1439 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1439_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1440_sub : n41SharedS10A5L5R127J101T3Kind0Row1440 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1440_sub
end ProofLab.Erdos1011N41
