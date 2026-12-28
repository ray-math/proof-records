import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row623 : Erdos1011Row := ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row627 : Erdos1011Row := ⟨[(26, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row633 : Erdos1011Row := ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row634 : Erdos1011Row := ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row637 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row638 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row640 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row641 : Erdos1011Row := ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row642 : Erdos1011Row := ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row645 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row646 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row648 : Erdos1011Row := ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row623,n41SharedConditionalS10A5L7R1013J405T2Kind0Row627,n41SharedConditionalS10A5L7R1013J405T2Kind0Row633,n41SharedConditionalS10A5L7R1013J405T2Kind0Row634,n41SharedConditionalS10A5L7R1013J405T2Kind0Row637,n41SharedConditionalS10A5L7R1013J405T2Kind0Row638,n41SharedConditionalS10A5L7R1013J405T2Kind0Row640,n41SharedConditionalS10A5L7R1013J405T2Kind0Row641,n41SharedConditionalS10A5L7R1013J405T2Kind0Row642,n41SharedConditionalS10A5L7R1013J405T2Kind0Row645,n41SharedConditionalS10A5L7R1013J405T2Kind0Row646,n41SharedConditionalS10A5L7R1013J405T2Kind0Row648]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [623, 627, 633, 634, 637, 638, 640, 641, 642, 645, 646, 648] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row623_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row623 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row623_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row627_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row627 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row627_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row633_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row633 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row633_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row634_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row634 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row634_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row637_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row637 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row637_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row638_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row638 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row638_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row640_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row640 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row640_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row641_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row641 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row641_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row642_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row642 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row642_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row645_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row645 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row645_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row646_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row646 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row646_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row648_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row648 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row648_sub
end ProofLab.Erdos1011N41
