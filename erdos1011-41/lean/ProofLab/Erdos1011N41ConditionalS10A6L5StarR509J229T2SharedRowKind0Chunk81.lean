import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2578 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2585 : Erdos1011Row := ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2586 : Erdos1011Row := ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2587 : Erdos1011Row := ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2588 : Erdos1011Row := ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2593 : Erdos1011Row := ⟨[(37, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2595 : Erdos1011Row := ⟨[(39, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2598 : Erdos1011Row := ⟨[(58, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2601 : Erdos1011Row := ⟨[(68, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2603 : Erdos1011Row := ⟨[(78, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2607 : Erdos1011Row := ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2578,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2582,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2585,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2586,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2587,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2588,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2593,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2595,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2598,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2601,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2603,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2607]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2578, 2582, 2585, 2586, 2587, 2588, 2593, 2595, 2598, 2601, 2603, 2607] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2578_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2578 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2578_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2582_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2582 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2582_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2585_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2585 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2585_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2586_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2586 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2586_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2587_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2587 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2587_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2588_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2588 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2588_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2593_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2593 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2593_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2595_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2595 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2595_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2598_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2598 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2598_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2601_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2601 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2601_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2603_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2603 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2603_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2607_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2607 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2607_sub
end ProofLab.Erdos1011N41
