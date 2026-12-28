import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1510 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1513 : Erdos1011Row := ⟨[(45, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1514 : Erdos1011Row := ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1515 : Erdos1011Row := ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1516 : Erdos1011Row := ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1517 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1522 : Erdos1011Row := ⟨[(27, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1523 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1524 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1525 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1526 : Erdos1011Row := ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1527 : Erdos1011Row := ⟨[(57, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk67 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1510,n41SharedS10A6L5StarR127J101T2Kind0Row1513,n41SharedS10A6L5StarR127J101T2Kind0Row1514,n41SharedS10A6L5StarR127J101T2Kind0Row1515,n41SharedS10A6L5StarR127J101T2Kind0Row1516,n41SharedS10A6L5StarR127J101T2Kind0Row1517,n41SharedS10A6L5StarR127J101T2Kind0Row1522,n41SharedS10A6L5StarR127J101T2Kind0Row1523,n41SharedS10A6L5StarR127J101T2Kind0Row1524,n41SharedS10A6L5StarR127J101T2Kind0Row1525,n41SharedS10A6L5StarR127J101T2Kind0Row1526,n41SharedS10A6L5StarR127J101T2Kind0Row1527]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk67_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk67 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1510, 1513, 1514, 1515, 1516, 1517, 1522, 1523, 1524, 1525, 1526, 1527] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk67, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk67_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1510_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1510 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1510_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1513_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1513 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1513_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1514_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1514 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1514_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1515_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1515 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1515_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1516_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1516 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1516_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1517_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1517 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1517_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1522_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1522 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1522_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1523_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1523 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1523_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1524_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1524 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1524_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1525_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1525 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1525_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1526_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1526 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1526_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1527_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1527 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1527_sub
end ProofLab.Erdos1011N41
