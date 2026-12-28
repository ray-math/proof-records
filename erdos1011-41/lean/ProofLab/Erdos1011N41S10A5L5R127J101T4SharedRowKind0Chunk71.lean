import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1625 : Erdos1011Row := ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1626 : Erdos1011Row := ⟨[(872, (1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1627 : Erdos1011Row := ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1628 : Erdos1011Row := ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1629 : Erdos1011Row := ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1632 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1633 : Erdos1011Row := ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1634 : Erdos1011Row := ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1635 : Erdos1011Row := ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1637 : Erdos1011Row := ⟨[(876, (1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1638 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1639 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk71 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1625,n41SharedS10A5L5R127J101T4Kind0Row1626,n41SharedS10A5L5R127J101T4Kind0Row1627,n41SharedS10A5L5R127J101T4Kind0Row1628,n41SharedS10A5L5R127J101T4Kind0Row1629,n41SharedS10A5L5R127J101T4Kind0Row1632,n41SharedS10A5L5R127J101T4Kind0Row1633,n41SharedS10A5L5R127J101T4Kind0Row1634,n41SharedS10A5L5R127J101T4Kind0Row1635,n41SharedS10A5L5R127J101T4Kind0Row1637,n41SharedS10A5L5R127J101T4Kind0Row1638,n41SharedS10A5L5R127J101T4Kind0Row1639]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk71_eq : n41SharedS10A5L5R127J101T4Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1625, 1626, 1627, 1628, 1629, 1632, 1633, 1634, 1635, 1637, 1638, 1639] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk71_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk71, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk71_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1625_sub : n41SharedS10A5L5R127J101T4Kind0Row1625 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1625_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1626_sub : n41SharedS10A5L5R127J101T4Kind0Row1626 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1626_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1627_sub : n41SharedS10A5L5R127J101T4Kind0Row1627 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1627_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1628_sub : n41SharedS10A5L5R127J101T4Kind0Row1628 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1628_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1629_sub : n41SharedS10A5L5R127J101T4Kind0Row1629 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1629_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1632_sub : n41SharedS10A5L5R127J101T4Kind0Row1632 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1632_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1633_sub : n41SharedS10A5L5R127J101T4Kind0Row1633 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1633_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1634_sub : n41SharedS10A5L5R127J101T4Kind0Row1634 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1634_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1635_sub : n41SharedS10A5L5R127J101T4Kind0Row1635 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1635_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1637_sub : n41SharedS10A5L5R127J101T4Kind0Row1637 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1637_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1638_sub : n41SharedS10A5L5R127J101T4Kind0Row1638 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1638_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1639_sub : n41SharedS10A5L5R127J101T4Kind0Row1639 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1639_sub
end ProofLab.Erdos1011N41
