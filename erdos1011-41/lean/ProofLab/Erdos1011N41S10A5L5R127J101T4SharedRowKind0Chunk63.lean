import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1429 : Erdos1011Row := ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1434 : Erdos1011Row := ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1436 : Erdos1011Row := ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1439 : Erdos1011Row := ⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1440 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1445 : Erdos1011Row := ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1446 : Erdos1011Row := ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1447 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1453 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1455 : Erdos1011Row := ⟨[(47, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1456 : Erdos1011Row := ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk63 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1429,n41SharedS10A5L5R127J101T4Kind0Row1433,n41SharedS10A5L5R127J101T4Kind0Row1434,n41SharedS10A5L5R127J101T4Kind0Row1436,n41SharedS10A5L5R127J101T4Kind0Row1439,n41SharedS10A5L5R127J101T4Kind0Row1440,n41SharedS10A5L5R127J101T4Kind0Row1445,n41SharedS10A5L5R127J101T4Kind0Row1446,n41SharedS10A5L5R127J101T4Kind0Row1447,n41SharedS10A5L5R127J101T4Kind0Row1453,n41SharedS10A5L5R127J101T4Kind0Row1455,n41SharedS10A5L5R127J101T4Kind0Row1456]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk63_eq : n41SharedS10A5L5R127J101T4Kind0Chunk63 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1429, 1433, 1434, 1436, 1439, 1440, 1445, 1446, 1447, 1453, 1455, 1456] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk63_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk63, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk63_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1429_sub : n41SharedS10A5L5R127J101T4Kind0Row1429 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1429_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1433_sub : n41SharedS10A5L5R127J101T4Kind0Row1433 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1433_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1434_sub : n41SharedS10A5L5R127J101T4Kind0Row1434 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1434_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1436_sub : n41SharedS10A5L5R127J101T4Kind0Row1436 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1436_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1439_sub : n41SharedS10A5L5R127J101T4Kind0Row1439 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1439_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1440_sub : n41SharedS10A5L5R127J101T4Kind0Row1440 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1440_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1445_sub : n41SharedS10A5L5R127J101T4Kind0Row1445 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1445_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1446_sub : n41SharedS10A5L5R127J101T4Kind0Row1446 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1446_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1447_sub : n41SharedS10A5L5R127J101T4Kind0Row1447 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1447_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1453_sub : n41SharedS10A5L5R127J101T4Kind0Row1453 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1453_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1455_sub : n41SharedS10A5L5R127J101T4Kind0Row1455 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1455_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1456_sub : n41SharedS10A5L5R127J101T4Kind0Row1456 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk63_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1456_sub
end ProofLab.Erdos1011N41
