import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1501 : Erdos1011Row := ⟨[(69, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1504 : Erdos1011Row := ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1506 : Erdos1011Row := ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1507 : Erdos1011Row := ⟨[(9, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1508 : Erdos1011Row := ⟨[(36, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1509 : Erdos1011Row := ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1510 : Erdos1011Row := ⟨[(39, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1512 : Erdos1011Row := ⟨[(69, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1516 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1519 : Erdos1011Row := ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1520 : Erdos1011Row := ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1521 : Erdos1011Row := ⟨[(39, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1501,n41SharedS10A5L5R127J101T2Kind0Row1504,n41SharedS10A5L5R127J101T2Kind0Row1506,n41SharedS10A5L5R127J101T2Kind0Row1507,n41SharedS10A5L5R127J101T2Kind0Row1508,n41SharedS10A5L5R127J101T2Kind0Row1509,n41SharedS10A5L5R127J101T2Kind0Row1510,n41SharedS10A5L5R127J101T2Kind0Row1512,n41SharedS10A5L5R127J101T2Kind0Row1516,n41SharedS10A5L5R127J101T2Kind0Row1519,n41SharedS10A5L5R127J101T2Kind0Row1520,n41SharedS10A5L5R127J101T2Kind0Row1521]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk60_eq : n41SharedS10A5L5R127J101T2Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1501, 1504, 1506, 1507, 1508, 1509, 1510, 1512, 1516, 1519, 1520, 1521] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk60, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1501_sub : n41SharedS10A5L5R127J101T2Kind0Row1501 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1501_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1504_sub : n41SharedS10A5L5R127J101T2Kind0Row1504 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1504_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1506_sub : n41SharedS10A5L5R127J101T2Kind0Row1506 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1506_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1507_sub : n41SharedS10A5L5R127J101T2Kind0Row1507 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1507_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1508_sub : n41SharedS10A5L5R127J101T2Kind0Row1508 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1508_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1509_sub : n41SharedS10A5L5R127J101T2Kind0Row1509 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1509_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1510_sub : n41SharedS10A5L5R127J101T2Kind0Row1510 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1510_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1512_sub : n41SharedS10A5L5R127J101T2Kind0Row1512 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1512_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1516_sub : n41SharedS10A5L5R127J101T2Kind0Row1516 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1516_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1519_sub : n41SharedS10A5L5R127J101T2Kind0Row1519 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1519_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1520_sub : n41SharedS10A5L5R127J101T2Kind0Row1520 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1520_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1521_sub : n41SharedS10A5L5R127J101T2Kind0Row1521 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1521_sub
end ProofLab.Erdos1011N41
