import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1476 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1480 : Erdos1011Row := ⟨[(27, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1481 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1483 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1488 : Erdos1011Row := ⟨[(7, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1489 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1491 : Erdos1011Row := ⟨[(27, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1492 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1493 : Erdos1011Row := ⟨[(67, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1494 : Erdos1011Row := ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1495 : Erdos1011Row := ⟨[(79, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1497 : Erdos1011Row := ⟨[(36, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk65 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1476,n41SharedS10A5L5R127J101T4Kind0Row1480,n41SharedS10A5L5R127J101T4Kind0Row1481,n41SharedS10A5L5R127J101T4Kind0Row1483,n41SharedS10A5L5R127J101T4Kind0Row1488,n41SharedS10A5L5R127J101T4Kind0Row1489,n41SharedS10A5L5R127J101T4Kind0Row1491,n41SharedS10A5L5R127J101T4Kind0Row1492,n41SharedS10A5L5R127J101T4Kind0Row1493,n41SharedS10A5L5R127J101T4Kind0Row1494,n41SharedS10A5L5R127J101T4Kind0Row1495,n41SharedS10A5L5R127J101T4Kind0Row1497]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk65_eq : n41SharedS10A5L5R127J101T4Kind0Chunk65 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1476, 1480, 1481, 1483, 1488, 1489, 1491, 1492, 1493, 1494, 1495, 1497] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk65_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk65, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk65_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1476_sub : n41SharedS10A5L5R127J101T4Kind0Row1476 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1476_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1480_sub : n41SharedS10A5L5R127J101T4Kind0Row1480 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1480_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1481_sub : n41SharedS10A5L5R127J101T4Kind0Row1481 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1481_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1483_sub : n41SharedS10A5L5R127J101T4Kind0Row1483 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1483_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1488_sub : n41SharedS10A5L5R127J101T4Kind0Row1488 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1488_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1489_sub : n41SharedS10A5L5R127J101T4Kind0Row1489 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1489_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1491_sub : n41SharedS10A5L5R127J101T4Kind0Row1491 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1491_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1492_sub : n41SharedS10A5L5R127J101T4Kind0Row1492 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1492_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1493_sub : n41SharedS10A5L5R127J101T4Kind0Row1493 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1493_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1494_sub : n41SharedS10A5L5R127J101T4Kind0Row1494 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1494_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1495_sub : n41SharedS10A5L5R127J101T4Kind0Row1495 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1495_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1497_sub : n41SharedS10A5L5R127J101T4Kind0Row1497 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1497_sub
end ProofLab.Erdos1011N41
