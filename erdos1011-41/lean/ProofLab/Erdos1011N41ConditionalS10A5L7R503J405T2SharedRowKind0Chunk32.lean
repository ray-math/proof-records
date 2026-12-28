import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row861 : Erdos1011Row := ⟨[(25, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row863 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row864 : Erdos1011Row := ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row865 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row866 : Erdos1011Row := ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row869 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row871 : Erdos1011Row := ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row873 : Erdos1011Row := ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row875 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row876 : Erdos1011Row := ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row878 : Erdos1011Row := ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row880 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row861,n41SharedConditionalS10A5L7R503J405T2Kind0Row863,n41SharedConditionalS10A5L7R503J405T2Kind0Row864,n41SharedConditionalS10A5L7R503J405T2Kind0Row865,n41SharedConditionalS10A5L7R503J405T2Kind0Row866,n41SharedConditionalS10A5L7R503J405T2Kind0Row869,n41SharedConditionalS10A5L7R503J405T2Kind0Row871,n41SharedConditionalS10A5L7R503J405T2Kind0Row873,n41SharedConditionalS10A5L7R503J405T2Kind0Row875,n41SharedConditionalS10A5L7R503J405T2Kind0Row876,n41SharedConditionalS10A5L7R503J405T2Kind0Row878,n41SharedConditionalS10A5L7R503J405T2Kind0Row880]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [861, 863, 864, 865, 866, 869, 871, 873, 875, 876, 878, 880] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row861_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row861 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row861_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row863_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row863 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row863_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row864_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row864 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row864_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row865_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row865 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row865_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row866_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row866 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row866_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row869_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row869 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row869_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row871_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row871 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row871_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row873_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row873 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row873_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row875_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row875 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row875_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row876_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row876 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row876_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row878_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row878 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row878_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row880_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row880 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row880_sub
end ProofLab.Erdos1011N41
