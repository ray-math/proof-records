import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row812 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row816 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row818 : Erdos1011Row := ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row819 : Erdos1011Row := ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row824 : Erdos1011Row := ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row827 : Erdos1011Row := ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row829 : Erdos1011Row := ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row830 : Erdos1011Row := ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row831 : Erdos1011Row := ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row832 : Erdos1011Row := ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row833 : Erdos1011Row := ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row834 : Erdos1011Row := ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row812,n41SharedConditionalS10A5L7R1013J405T2Kind0Row816,n41SharedConditionalS10A5L7R1013J405T2Kind0Row818,n41SharedConditionalS10A5L7R1013J405T2Kind0Row819,n41SharedConditionalS10A5L7R1013J405T2Kind0Row824,n41SharedConditionalS10A5L7R1013J405T2Kind0Row827,n41SharedConditionalS10A5L7R1013J405T2Kind0Row829,n41SharedConditionalS10A5L7R1013J405T2Kind0Row830,n41SharedConditionalS10A5L7R1013J405T2Kind0Row831,n41SharedConditionalS10A5L7R1013J405T2Kind0Row832,n41SharedConditionalS10A5L7R1013J405T2Kind0Row833,n41SharedConditionalS10A5L7R1013J405T2Kind0Row834]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [812, 816, 818, 819, 824, 827, 829, 830, 831, 832, 833, 834] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row812_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row812 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row812_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row816_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row816 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row816_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row818_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row818 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row818_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row819_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row819 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row819_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row824_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row824 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row824_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row827_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row827 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row827_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row829_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row829 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row829_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row830_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row830 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row830_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row831_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row831 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row831_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row832_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row832 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row832_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row833_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row833 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row833_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row834_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row834 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row834_sub
end ProofLab.Erdos1011N41
