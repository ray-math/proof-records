import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1602 : Erdos1011Row := ⟨[(67, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1603 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1606 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1607 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1608 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1609 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1612 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1613 : Erdos1011Row := ⟨[(67, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1614 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1616 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1617 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1618 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk65 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1602,n41SharedS10A5L5R127J101T2Kind0Row1603,n41SharedS10A5L5R127J101T2Kind0Row1606,n41SharedS10A5L5R127J101T2Kind0Row1607,n41SharedS10A5L5R127J101T2Kind0Row1608,n41SharedS10A5L5R127J101T2Kind0Row1609,n41SharedS10A5L5R127J101T2Kind0Row1612,n41SharedS10A5L5R127J101T2Kind0Row1613,n41SharedS10A5L5R127J101T2Kind0Row1614,n41SharedS10A5L5R127J101T2Kind0Row1616,n41SharedS10A5L5R127J101T2Kind0Row1617,n41SharedS10A5L5R127J101T2Kind0Row1618]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk65_eq : n41SharedS10A5L5R127J101T2Kind0Chunk65 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1602, 1603, 1606, 1607, 1608, 1609, 1612, 1613, 1614, 1616, 1617, 1618] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk65_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk65, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk65_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1602_sub : n41SharedS10A5L5R127J101T2Kind0Row1602 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1602_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1603_sub : n41SharedS10A5L5R127J101T2Kind0Row1603 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1603_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1606_sub : n41SharedS10A5L5R127J101T2Kind0Row1606 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1606_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1607_sub : n41SharedS10A5L5R127J101T2Kind0Row1607 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1607_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1608_sub : n41SharedS10A5L5R127J101T2Kind0Row1608 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1608_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1609_sub : n41SharedS10A5L5R127J101T2Kind0Row1609 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1609_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1612_sub : n41SharedS10A5L5R127J101T2Kind0Row1612 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1612_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1613_sub : n41SharedS10A5L5R127J101T2Kind0Row1613 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1613_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1614_sub : n41SharedS10A5L5R127J101T2Kind0Row1614 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1614_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1616_sub : n41SharedS10A5L5R127J101T2Kind0Row1616 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1616_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1617_sub : n41SharedS10A5L5R127J101T2Kind0Row1617 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1617_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1618_sub : n41SharedS10A5L5R127J101T2Kind0Row1618 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk65_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1618_sub
end ProofLab.Erdos1011N41
