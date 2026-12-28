import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row517 : Erdos1011Row := ⟨[(518, (1 : Int)), (15, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row519 : Erdos1011Row := ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row520 : Erdos1011Row := ⟨[(18, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row521 : Erdos1011Row := ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row522 : Erdos1011Row := ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row524 : Erdos1011Row := ⟨[(520, (1 : Int)), (25, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row525 : Erdos1011Row := ⟨[(25, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row528 : Erdos1011Row := ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row529 : Erdos1011Row := ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row533 : Erdos1011Row := ⟨[(5, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row536 : Erdos1011Row := ⟨[(25, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row539 : Erdos1011Row := ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row517,n41SharedConditionalS10A5L7R503J405T2Kind0Row519,n41SharedConditionalS10A5L7R503J405T2Kind0Row520,n41SharedConditionalS10A5L7R503J405T2Kind0Row521,n41SharedConditionalS10A5L7R503J405T2Kind0Row522,n41SharedConditionalS10A5L7R503J405T2Kind0Row524,n41SharedConditionalS10A5L7R503J405T2Kind0Row525,n41SharedConditionalS10A5L7R503J405T2Kind0Row528,n41SharedConditionalS10A5L7R503J405T2Kind0Row529,n41SharedConditionalS10A5L7R503J405T2Kind0Row533,n41SharedConditionalS10A5L7R503J405T2Kind0Row536,n41SharedConditionalS10A5L7R503J405T2Kind0Row539]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [517, 519, 520, 521, 522, 524, 525, 528, 529, 533, 536, 539] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row517_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row517 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row517_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row519_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row519 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row519_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row520_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row520 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row520_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row521_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row521 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row521_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row522_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row522 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row522_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row524_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row524 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row524_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row525_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row525 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row525_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row528_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row528 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row528_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row529_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row529 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row529_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row533_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row533 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row533_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row536_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row536 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row536_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row539_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row539 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row539_sub
end ProofLab.Erdos1011N41
