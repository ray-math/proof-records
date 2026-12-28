import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1573 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1574 : Erdos1011Row := ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1579 : Erdos1011Row := ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1581 : Erdos1011Row := ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1586 : Erdos1011Row := ⟨[(27, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1587 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1589 : Erdos1011Row := ⟨[(57, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1590 : Erdos1011Row := ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1591 : Erdos1011Row := ⟨[(67, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1592 : Erdos1011Row := ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1595 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1596 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1573,n41SharedS10A5L5R127J101T5Kind0Row1574,n41SharedS10A5L5R127J101T5Kind0Row1579,n41SharedS10A5L5R127J101T5Kind0Row1581,n41SharedS10A5L5R127J101T5Kind0Row1586,n41SharedS10A5L5R127J101T5Kind0Row1587,n41SharedS10A5L5R127J101T5Kind0Row1589,n41SharedS10A5L5R127J101T5Kind0Row1590,n41SharedS10A5L5R127J101T5Kind0Row1591,n41SharedS10A5L5R127J101T5Kind0Row1592,n41SharedS10A5L5R127J101T5Kind0Row1595,n41SharedS10A5L5R127J101T5Kind0Row1596]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk42_eq : n41SharedS10A5L5R127J101T5Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1573, 1574, 1579, 1581, 1586, 1587, 1589, 1590, 1591, 1592, 1595, 1596] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk42, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1573_sub : n41SharedS10A5L5R127J101T5Kind0Row1573 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1573_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1574_sub : n41SharedS10A5L5R127J101T5Kind0Row1574 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1574_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1579_sub : n41SharedS10A5L5R127J101T5Kind0Row1579 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1579_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1581_sub : n41SharedS10A5L5R127J101T5Kind0Row1581 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1581_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1586_sub : n41SharedS10A5L5R127J101T5Kind0Row1586 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1586_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1587_sub : n41SharedS10A5L5R127J101T5Kind0Row1587 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1587_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1589_sub : n41SharedS10A5L5R127J101T5Kind0Row1589 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1589_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1590_sub : n41SharedS10A5L5R127J101T5Kind0Row1590 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1590_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1591_sub : n41SharedS10A5L5R127J101T5Kind0Row1591 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1591_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1592_sub : n41SharedS10A5L5R127J101T5Kind0Row1592 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1592_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1595_sub : n41SharedS10A5L5R127J101T5Kind0Row1595 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1595_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1596_sub : n41SharedS10A5L5R127J101T5Kind0Row1596 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1596_sub
end ProofLab.Erdos1011N41
