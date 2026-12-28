import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row465 : Erdos1011Row := ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row467 : Erdos1011Row := ⟨[(35, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row468 : Erdos1011Row := ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row469 : Erdos1011Row := ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row471 : Erdos1011Row := ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row472 : Erdos1011Row := ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row474 : Erdos1011Row := ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row477 : Erdos1011Row := ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row478 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row479 : Erdos1011Row := ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row480 : Erdos1011Row := ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row482 : Erdos1011Row := ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk16 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row465,n41SharedS10A5L5R127J101T4Kind0Row467,n41SharedS10A5L5R127J101T4Kind0Row468,n41SharedS10A5L5R127J101T4Kind0Row469,n41SharedS10A5L5R127J101T4Kind0Row471,n41SharedS10A5L5R127J101T4Kind0Row472,n41SharedS10A5L5R127J101T4Kind0Row474,n41SharedS10A5L5R127J101T4Kind0Row477,n41SharedS10A5L5R127J101T4Kind0Row478,n41SharedS10A5L5R127J101T4Kind0Row479,n41SharedS10A5L5R127J101T4Kind0Row480,n41SharedS10A5L5R127J101T4Kind0Row482]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk16_eq : n41SharedS10A5L5R127J101T4Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [465, 467, 468, 469, 471, 472, 474, 477, 478, 479, 480, 482] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk16_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk16, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row465_sub : n41SharedS10A5L5R127J101T4Kind0Row465 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row465_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row467_sub : n41SharedS10A5L5R127J101T4Kind0Row467 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row467_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row468_sub : n41SharedS10A5L5R127J101T4Kind0Row468 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row468_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row469_sub : n41SharedS10A5L5R127J101T4Kind0Row469 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row469_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row471_sub : n41SharedS10A5L5R127J101T4Kind0Row471 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row471_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row472_sub : n41SharedS10A5L5R127J101T4Kind0Row472 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row472_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row474_sub : n41SharedS10A5L5R127J101T4Kind0Row474 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row474_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row477_sub : n41SharedS10A5L5R127J101T4Kind0Row477 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row477_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row478_sub : n41SharedS10A5L5R127J101T4Kind0Row478 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row478_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row479_sub : n41SharedS10A5L5R127J101T4Kind0Row479 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row479_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row480_sub : n41SharedS10A5L5R127J101T4Kind0Row480 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row480_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row482_sub : n41SharedS10A5L5R127J101T4Kind0Row482 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row482_sub
end ProofLab.Erdos1011N41
