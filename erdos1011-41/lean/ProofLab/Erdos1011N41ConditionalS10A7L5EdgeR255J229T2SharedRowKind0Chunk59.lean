import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2963 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2963]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2963] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2963_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2963 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2963_sub
end ProofLab.Erdos1011N41
