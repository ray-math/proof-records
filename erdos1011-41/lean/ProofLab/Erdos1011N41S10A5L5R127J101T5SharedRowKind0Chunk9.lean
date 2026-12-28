import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row486 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row487 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row489 : Erdos1011Row := ⟨[(35, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row498 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row503 : Erdos1011Row := ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row504 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row505 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row520 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row533 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row538 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row539 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row553 : Erdos1011Row := ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row486,n41SharedS10A5L5R127J101T5Kind0Row487,n41SharedS10A5L5R127J101T5Kind0Row489,n41SharedS10A5L5R127J101T5Kind0Row498,n41SharedS10A5L5R127J101T5Kind0Row503,n41SharedS10A5L5R127J101T5Kind0Row504,n41SharedS10A5L5R127J101T5Kind0Row505,n41SharedS10A5L5R127J101T5Kind0Row520,n41SharedS10A5L5R127J101T5Kind0Row533,n41SharedS10A5L5R127J101T5Kind0Row538,n41SharedS10A5L5R127J101T5Kind0Row539,n41SharedS10A5L5R127J101T5Kind0Row553]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk9_eq : n41SharedS10A5L5R127J101T5Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [486, 487, 489, 498, 503, 504, 505, 520, 533, 538, 539, 553] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk9, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row486_sub : n41SharedS10A5L5R127J101T5Kind0Row486 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row486_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row487_sub : n41SharedS10A5L5R127J101T5Kind0Row487 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row487_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row489_sub : n41SharedS10A5L5R127J101T5Kind0Row489 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row489_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row498_sub : n41SharedS10A5L5R127J101T5Kind0Row498 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row498_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row503_sub : n41SharedS10A5L5R127J101T5Kind0Row503 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row503_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row504_sub : n41SharedS10A5L5R127J101T5Kind0Row504 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row504_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row505_sub : n41SharedS10A5L5R127J101T5Kind0Row505 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row505_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row520_sub : n41SharedS10A5L5R127J101T5Kind0Row520 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row520_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row533_sub : n41SharedS10A5L5R127J101T5Kind0Row533 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row533_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row538_sub : n41SharedS10A5L5R127J101T5Kind0Row538 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row538_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row539_sub : n41SharedS10A5L5R127J101T5Kind0Row539 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row539_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row553_sub : n41SharedS10A5L5R127J101T5Kind0Row553 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row553_sub
end ProofLab.Erdos1011N41
