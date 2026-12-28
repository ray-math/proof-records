import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2583 : Erdos1011Row := ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2585 : Erdos1011Row := ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2586 : Erdos1011Row := ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2587 : Erdos1011Row := ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2588 : Erdos1011Row := ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2589 : Erdos1011Row := ⟨[(89, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2591 : Erdos1011Row := ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2592 : Erdos1011Row := ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2593 : Erdos1011Row := ⟨[(37, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2594 : Erdos1011Row := ⟨[(38, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2595 : Erdos1011Row := ⟨[(39, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2598 : Erdos1011Row := ⟨[(58, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2583,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2585,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2586,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2587,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2588,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2589,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2591,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2592,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2593,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2594,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2595,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2598]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2583, 2585, 2586, 2587, 2588, 2589, 2591, 2592, 2593, 2594, 2595, 2598] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2583_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2583 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2583_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2585_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2585 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2585_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2586_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2586 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2586_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2587_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2587 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2587_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2588_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2588 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2588_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2589_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2589 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2589_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2591_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2591 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2591_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2592_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2592 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2592_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2593_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2593 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2593_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2594_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2594 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2594_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2595_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2595 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2595_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2598_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2598 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk106_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2598_sub
end ProofLab.Erdos1011N41
