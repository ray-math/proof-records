import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row483 : Erdos1011Row := ⟨[(67, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row486 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row487 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row488 : Erdos1011Row := ⟨[(17, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row489 : Erdos1011Row := ⟨[(35, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row490 : Erdos1011Row := ⟨[(36, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row491 : Erdos1011Row := ⟨[(37, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row493 : Erdos1011Row := ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row494 : Erdos1011Row := ⟨[(67, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row496 : Erdos1011Row := ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row497 : Erdos1011Row := ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row498 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk17 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row483,n41SharedS10A5L5R127J101T4Kind0Row486,n41SharedS10A5L5R127J101T4Kind0Row487,n41SharedS10A5L5R127J101T4Kind0Row488,n41SharedS10A5L5R127J101T4Kind0Row489,n41SharedS10A5L5R127J101T4Kind0Row490,n41SharedS10A5L5R127J101T4Kind0Row491,n41SharedS10A5L5R127J101T4Kind0Row493,n41SharedS10A5L5R127J101T4Kind0Row494,n41SharedS10A5L5R127J101T4Kind0Row496,n41SharedS10A5L5R127J101T4Kind0Row497,n41SharedS10A5L5R127J101T4Kind0Row498]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk17_eq : n41SharedS10A5L5R127J101T4Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [483, 486, 487, 488, 489, 490, 491, 493, 494, 496, 497, 498] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk17_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk17, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row483_sub : n41SharedS10A5L5R127J101T4Kind0Row483 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row483_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row486_sub : n41SharedS10A5L5R127J101T4Kind0Row486 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row486_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row487_sub : n41SharedS10A5L5R127J101T4Kind0Row487 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row487_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row488_sub : n41SharedS10A5L5R127J101T4Kind0Row488 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row488_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row489_sub : n41SharedS10A5L5R127J101T4Kind0Row489 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row489_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row490_sub : n41SharedS10A5L5R127J101T4Kind0Row490 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row490_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row491_sub : n41SharedS10A5L5R127J101T4Kind0Row491 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row491_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row493_sub : n41SharedS10A5L5R127J101T4Kind0Row493 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row493_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row494_sub : n41SharedS10A5L5R127J101T4Kind0Row494 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row494_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row496_sub : n41SharedS10A5L5R127J101T4Kind0Row496 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row496_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row497_sub : n41SharedS10A5L5R127J101T4Kind0Row497 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row497_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row498_sub : n41SharedS10A5L5R127J101T4Kind0Row498 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row498_sub
end ProofLab.Erdos1011N41
