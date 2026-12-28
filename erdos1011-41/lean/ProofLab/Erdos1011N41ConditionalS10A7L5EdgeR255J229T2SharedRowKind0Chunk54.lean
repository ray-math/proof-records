import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2540 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2549 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2551 : Erdos1011Row := ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2568 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2569 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2585 : Erdos1011Row := ⟨[(8, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2586 : Erdos1011Row := ⟨[(9, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2590 : Erdos1011Row := ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2591 : Erdos1011Row := ⟨[(29, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2603 : Erdos1011Row := ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2604 : Erdos1011Row := ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2606 : Erdos1011Row := ⟨[(38, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2540,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2549,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2551,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2568,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2569,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2585,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2586,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2590,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2591,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2603,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2604,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2606]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2540, 2549, 2551, 2568, 2569, 2585, 2586, 2590, 2591, 2603, 2604, 2606] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2540_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2540 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2540_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2549_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2549 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2549_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2551_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2551 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2551_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2568_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2568 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2568_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2569_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2569 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2569_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2585_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2585 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2585_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2586_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2586 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2586_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2590_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2590 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2590_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2591_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2591 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2591_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2603_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2603 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2603_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2604_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2604 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2604_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2606_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2606 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2606_sub
end ProofLab.Erdos1011N41
