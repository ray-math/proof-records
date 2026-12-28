import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1579 : Erdos1011Row := ⟨[(37, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1580 : Erdos1011Row := ⟨[(39, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1581 : Erdos1011Row := ⟨[(67, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1582 : Erdos1011Row := ⟨[(69, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1586 : Erdos1011Row := ⟨[(16, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1587 : Erdos1011Row := ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1588 : Erdos1011Row := ⟨[(19, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1589 : Erdos1011Row := ⟨[(36, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1590 : Erdos1011Row := ⟨[(37, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1591 : Erdos1011Row := ⟨[(39, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1592 : Erdos1011Row := ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1593 : Erdos1011Row := ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk71 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1579,n41SharedS10A6L5StarR127J101T2Kind0Row1580,n41SharedS10A6L5StarR127J101T2Kind0Row1581,n41SharedS10A6L5StarR127J101T2Kind0Row1582,n41SharedS10A6L5StarR127J101T2Kind0Row1586,n41SharedS10A6L5StarR127J101T2Kind0Row1587,n41SharedS10A6L5StarR127J101T2Kind0Row1588,n41SharedS10A6L5StarR127J101T2Kind0Row1589,n41SharedS10A6L5StarR127J101T2Kind0Row1590,n41SharedS10A6L5StarR127J101T2Kind0Row1591,n41SharedS10A6L5StarR127J101T2Kind0Row1592,n41SharedS10A6L5StarR127J101T2Kind0Row1593]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk71_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1579, 1580, 1581, 1582, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk71, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk71_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1579_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1579 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1579_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1580_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1580 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1580_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1581_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1581 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1581_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1582_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1582 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1582_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1586_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1586 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1586_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1587_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1587 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1587_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1588_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1588 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1588_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1589_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1589 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1589_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1590_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1590 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1590_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1591_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1591 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1591_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1592_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1592 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1592_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1593_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1593 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1593_sub
end ProofLab.Erdos1011N41
