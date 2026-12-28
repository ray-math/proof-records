import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1609 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1612 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1614 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1616 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1617 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1618 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1619 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1620 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1621 : Erdos1011Row := ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1622 : Erdos1011Row := ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1623 : Erdos1011Row := ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1624 : Erdos1011Row := ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk70 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1609,n41SharedS10A5L5R127J101T4Kind0Row1612,n41SharedS10A5L5R127J101T4Kind0Row1614,n41SharedS10A5L5R127J101T4Kind0Row1616,n41SharedS10A5L5R127J101T4Kind0Row1617,n41SharedS10A5L5R127J101T4Kind0Row1618,n41SharedS10A5L5R127J101T4Kind0Row1619,n41SharedS10A5L5R127J101T4Kind0Row1620,n41SharedS10A5L5R127J101T4Kind0Row1621,n41SharedS10A5L5R127J101T4Kind0Row1622,n41SharedS10A5L5R127J101T4Kind0Row1623,n41SharedS10A5L5R127J101T4Kind0Row1624]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk70_eq : n41SharedS10A5L5R127J101T4Kind0Chunk70 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1609, 1612, 1614, 1616, 1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk70_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk70, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk70_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1609_sub : n41SharedS10A5L5R127J101T4Kind0Row1609 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1609_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1612_sub : n41SharedS10A5L5R127J101T4Kind0Row1612 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1612_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1614_sub : n41SharedS10A5L5R127J101T4Kind0Row1614 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1614_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1616_sub : n41SharedS10A5L5R127J101T4Kind0Row1616 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1616_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1617_sub : n41SharedS10A5L5R127J101T4Kind0Row1617 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1617_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1618_sub : n41SharedS10A5L5R127J101T4Kind0Row1618 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1618_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1619_sub : n41SharedS10A5L5R127J101T4Kind0Row1619 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1619_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1620_sub : n41SharedS10A5L5R127J101T4Kind0Row1620 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1620_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1621_sub : n41SharedS10A5L5R127J101T4Kind0Row1621 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1621_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1622_sub : n41SharedS10A5L5R127J101T4Kind0Row1622 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1622_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1623_sub : n41SharedS10A5L5R127J101T4Kind0Row1623 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1623_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1624_sub : n41SharedS10A5L5R127J101T4Kind0Row1624 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1624_sub
end ProofLab.Erdos1011N41
