import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row865 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row867 : Erdos1011Row := ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row868 : Erdos1011Row := ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row871 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row872 : Erdos1011Row := ⟨[(5, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row876 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row878 : Erdos1011Row := ⟨[(57, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row879 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row884 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row887 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row889 : Erdos1011Row := ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row890 : Erdos1011Row := ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row865,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row867,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row868,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row871,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row872,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row876,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row878,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row879,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row884,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row887,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row889,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row890]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [865, 867, 868, 871, 872, 876, 878, 879, 884, 887, 889, 890] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row865_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row865 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row865_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row867_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row867 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row867_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row868_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row868 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row868_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row871_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row871 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row871_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row872_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row872 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row872_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row876_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row876 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row876_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row878_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row878 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row878_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row879_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row879 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row879_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row884_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row884 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row884_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row887_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row887 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row887_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row889_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row889 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row889_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row890_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row890 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row890_sub
end ProofLab.Erdos1011N41
