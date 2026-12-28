import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row123 : Erdos1011Row := ⟨[(58, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row124 : Erdos1011Row := ⟨[(59, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row125 : Erdos1011Row := ⟨[(67, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row126 : Erdos1011Row := ⟨[(68, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row127 : Erdos1011Row := ⟨[(69, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row128 : Erdos1011Row := ⟨[(78, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row129 : Erdos1011Row := ⟨[(79, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row130 : Erdos1011Row := ⟨[(89, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row160 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row162 : Erdos1011Row := ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row165 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row166 : Erdos1011Row := ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row123,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row124,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row125,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row126,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row127,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row128,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row129,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row130,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row160,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row162,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row165,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row166]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [123, 124, 125, 126, 127, 128, 129, 130, 160, 162, 165, 166] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row123_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row123 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row123_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row124_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row124 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row124_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row125_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row125 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row125_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row126_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row126 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row126_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row127_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row127 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row127_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row128_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row128 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row128_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row129_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row129 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row129_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row130_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row130 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row130_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row160_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row160 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row160_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row162_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row162 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row162_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row165_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row165 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row165_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row166_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row166 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row166_sub
end ProofLab.Erdos1011N41
