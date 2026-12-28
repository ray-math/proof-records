import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row460 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row461 : Erdos1011Row := ⟨[(38, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row481 : Erdos1011Row := ⟨[(502, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row482 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row483 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row484 : Erdos1011Row := ⟨[(18, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row495 : Erdos1011Row := ⟨[(505, (1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row496 : Erdos1011Row := ⟨[(2, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row497 : Erdos1011Row := ⟨[(4, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row498 : Erdos1011Row := ⟨[(7, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row499 : Erdos1011Row := ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row500 : Erdos1011Row := ⟨[(24, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row460,n41SharedConditionalS10A5L7R503J405T2Kind0Row461,n41SharedConditionalS10A5L7R503J405T2Kind0Row481,n41SharedConditionalS10A5L7R503J405T2Kind0Row482,n41SharedConditionalS10A5L7R503J405T2Kind0Row483,n41SharedConditionalS10A5L7R503J405T2Kind0Row484,n41SharedConditionalS10A5L7R503J405T2Kind0Row495,n41SharedConditionalS10A5L7R503J405T2Kind0Row496,n41SharedConditionalS10A5L7R503J405T2Kind0Row497,n41SharedConditionalS10A5L7R503J405T2Kind0Row498,n41SharedConditionalS10A5L7R503J405T2Kind0Row499,n41SharedConditionalS10A5L7R503J405T2Kind0Row500]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [460, 461, 481, 482, 483, 484, 495, 496, 497, 498, 499, 500] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row460_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row460 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row460_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row461_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row461 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row461_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row481_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row481 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row481_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row482_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row482 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row482_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row483_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row483 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row483_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row484_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row484 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row484_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row495_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row495 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row495_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row496_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row496 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row496_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row497_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row497 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row497_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row498_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row498 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row498_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row499_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row499 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row499_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row500_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row500 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row500_sub
end ProofLab.Erdos1011N41
