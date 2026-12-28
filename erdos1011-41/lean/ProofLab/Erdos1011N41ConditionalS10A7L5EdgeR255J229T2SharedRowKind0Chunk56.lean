import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2648 : Erdos1011Row := ⟨[(36, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2649 : Erdos1011Row := ⟨[(37, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2650 : Erdos1011Row := ⟨[(38, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2651 : Erdos1011Row := ⟨[(39, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2663 : Erdos1011Row := ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2664 : Erdos1011Row := ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2665 : Erdos1011Row := ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2667 : Erdos1011Row := ⟨[(49, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2679 : Erdos1011Row := ⟨[(14, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2680 : Erdos1011Row := ⟨[(15, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2681 : Erdos1011Row := ⟨[(16, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2682 : Erdos1011Row := ⟨[(17, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2648,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2649,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2650,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2651,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2663,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2664,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2665,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2667,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2679,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2680,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2681,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2682]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2648, 2649, 2650, 2651, 2663, 2664, 2665, 2667, 2679, 2680, 2681, 2682] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2648_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2648 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2648_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2649_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2649 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2649_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2650_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2650 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2650_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2651_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2651 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2651_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2663_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2663 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2663_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2664_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2664 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2664_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2665_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2665 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2665_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2667_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2667 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2667_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2679_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2679 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2679_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2680_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2680 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2680_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2681_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2681 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2681_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2682_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2682 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2682_sub
end ProofLab.Erdos1011N41
