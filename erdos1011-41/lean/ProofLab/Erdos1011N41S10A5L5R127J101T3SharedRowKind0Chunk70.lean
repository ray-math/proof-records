import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1591 : Erdos1011Row := ⟨[(67, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1592 : Erdos1011Row := ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1595 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1596 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1600 : Erdos1011Row := ⟨[(57, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1601 : Erdos1011Row := ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1602 : Erdos1011Row := ⟨[(67, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1603 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1606 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1607 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1608 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1609 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk70 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1591,n41SharedS10A5L5R127J101T3Kind0Row1592,n41SharedS10A5L5R127J101T3Kind0Row1595,n41SharedS10A5L5R127J101T3Kind0Row1596,n41SharedS10A5L5R127J101T3Kind0Row1600,n41SharedS10A5L5R127J101T3Kind0Row1601,n41SharedS10A5L5R127J101T3Kind0Row1602,n41SharedS10A5L5R127J101T3Kind0Row1603,n41SharedS10A5L5R127J101T3Kind0Row1606,n41SharedS10A5L5R127J101T3Kind0Row1607,n41SharedS10A5L5R127J101T3Kind0Row1608,n41SharedS10A5L5R127J101T3Kind0Row1609]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk70_eq : n41SharedS10A5L5R127J101T3Kind0Chunk70 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1591, 1592, 1595, 1596, 1600, 1601, 1602, 1603, 1606, 1607, 1608, 1609] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk70_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk70, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk70_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1591_sub : n41SharedS10A5L5R127J101T3Kind0Row1591 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1591_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1592_sub : n41SharedS10A5L5R127J101T3Kind0Row1592 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1592_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1595_sub : n41SharedS10A5L5R127J101T3Kind0Row1595 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1595_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1596_sub : n41SharedS10A5L5R127J101T3Kind0Row1596 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1596_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1600_sub : n41SharedS10A5L5R127J101T3Kind0Row1600 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1600_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1601_sub : n41SharedS10A5L5R127J101T3Kind0Row1601 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1601_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1602_sub : n41SharedS10A5L5R127J101T3Kind0Row1602 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1602_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1603_sub : n41SharedS10A5L5R127J101T3Kind0Row1603 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1603_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1606_sub : n41SharedS10A5L5R127J101T3Kind0Row1606 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1606_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1607_sub : n41SharedS10A5L5R127J101T3Kind0Row1607 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1607_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1608_sub : n41SharedS10A5L5R127J101T3Kind0Row1608 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1608_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1609_sub : n41SharedS10A5L5R127J101T3Kind0Row1609 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1609_sub
end ProofLab.Erdos1011N41
