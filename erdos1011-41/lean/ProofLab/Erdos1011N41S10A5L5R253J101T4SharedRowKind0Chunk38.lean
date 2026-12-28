import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1417 : Erdos1011Row := ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1418 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1428 : Erdos1011Row := ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1435 : Erdos1011Row := ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1436 : Erdos1011Row := ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1440 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1444 : Erdos1011Row := ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1446 : Erdos1011Row := ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1447 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1452 : Erdos1011Row := ⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1455 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk38 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1417,n41SharedS10A5L5R253J101T4Kind0Row1418,n41SharedS10A5L5R253J101T4Kind0Row1428,n41SharedS10A5L5R253J101T4Kind0Row1433,n41SharedS10A5L5R253J101T4Kind0Row1435,n41SharedS10A5L5R253J101T4Kind0Row1436,n41SharedS10A5L5R253J101T4Kind0Row1440,n41SharedS10A5L5R253J101T4Kind0Row1444,n41SharedS10A5L5R253J101T4Kind0Row1446,n41SharedS10A5L5R253J101T4Kind0Row1447,n41SharedS10A5L5R253J101T4Kind0Row1452,n41SharedS10A5L5R253J101T4Kind0Row1455]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk38_eq : n41SharedS10A5L5R253J101T4Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1417, 1418, 1428, 1433, 1435, 1436, 1440, 1444, 1446, 1447, 1452, 1455] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk38_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk38, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk38_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1417_sub : n41SharedS10A5L5R253J101T4Kind0Row1417 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1417_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1418_sub : n41SharedS10A5L5R253J101T4Kind0Row1418 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1418_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1428_sub : n41SharedS10A5L5R253J101T4Kind0Row1428 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1428_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1433_sub : n41SharedS10A5L5R253J101T4Kind0Row1433 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1433_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1435_sub : n41SharedS10A5L5R253J101T4Kind0Row1435 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1435_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1436_sub : n41SharedS10A5L5R253J101T4Kind0Row1436 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1436_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1440_sub : n41SharedS10A5L5R253J101T4Kind0Row1440 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1440_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1444_sub : n41SharedS10A5L5R253J101T4Kind0Row1444 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1444_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1446_sub : n41SharedS10A5L5R253J101T4Kind0Row1446 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1446_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1447_sub : n41SharedS10A5L5R253J101T4Kind0Row1447 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1447_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1452_sub : n41SharedS10A5L5R253J101T4Kind0Row1452 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1452_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1455_sub : n41SharedS10A5L5R253J101T4Kind0Row1455 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1455_sub
end ProofLab.Erdos1011N41
