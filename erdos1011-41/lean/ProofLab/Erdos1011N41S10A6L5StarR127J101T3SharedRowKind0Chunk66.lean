import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1530 : Erdos1011Row := ⟨[(804, (1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1531 : Erdos1011Row := ⟨[(67, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1532 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1533 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1536 : Erdos1011Row := ⟨[(7, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1537 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1538 : Erdos1011Row := ⟨[(67, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1539 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1542 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1545 : Erdos1011Row := ⟨[(67, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1546 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1550 : Erdos1011Row := ⟨[(27, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk66 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1530,n41SharedS10A6L5StarR127J101T3Kind0Row1531,n41SharedS10A6L5StarR127J101T3Kind0Row1532,n41SharedS10A6L5StarR127J101T3Kind0Row1533,n41SharedS10A6L5StarR127J101T3Kind0Row1536,n41SharedS10A6L5StarR127J101T3Kind0Row1537,n41SharedS10A6L5StarR127J101T3Kind0Row1538,n41SharedS10A6L5StarR127J101T3Kind0Row1539,n41SharedS10A6L5StarR127J101T3Kind0Row1542,n41SharedS10A6L5StarR127J101T3Kind0Row1545,n41SharedS10A6L5StarR127J101T3Kind0Row1546,n41SharedS10A6L5StarR127J101T3Kind0Row1550]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk66_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1530, 1531, 1532, 1533, 1536, 1537, 1538, 1539, 1542, 1545, 1546, 1550] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk66, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk66_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1530_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1530 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1530_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1531_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1531 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1531_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1532_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1532 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1532_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1533_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1533 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1533_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1536_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1536 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1536_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1537_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1537 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1537_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1538_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1538_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1539_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1539 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1539_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1542_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1542 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1542_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1545_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1545 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1545_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1546_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1546 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1546_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1550_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1550 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1550_sub
end ProofLab.Erdos1011N41
