import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row781 : Erdos1011Row := ⟨[(37, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row786 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row788 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row803 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row804 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row820 : Erdos1011Row := ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row823 : Erdos1011Row := ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row825 : Erdos1011Row := ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row827 : Erdos1011Row := ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row828 : Erdos1011Row := ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row829 : Erdos1011Row := ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row832 : Erdos1011Row := ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row781,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row786,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row788,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row803,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row804,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row820,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row823,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row825,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row827,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row828,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row829,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row832]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [781, 786, 788, 803, 804, 820, 823, 825, 827, 828, 829, 832] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row781_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row781 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row781_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row786_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row786 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row786_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row788_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row788 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row788_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row803_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row803 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row803_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row804_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row804 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row804_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row820_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row820 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row820_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row823_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row823 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row823_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row825_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row825 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row825_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row827_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row827 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row827_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row828_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row828 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row828_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row829_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row829 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row829_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row832_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row832 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row832_sub
end ProofLab.Erdos1011N41
