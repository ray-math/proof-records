import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2187 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2191 : Erdos1011Row := ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2192 : Erdos1011Row := ⟨[(38, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2193 : Erdos1011Row := ⟨[(39, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2199 : Erdos1011Row := ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2202 : Erdos1011Row := ⟨[(37, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2203 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2204 : Erdos1011Row := ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2211 : Erdos1011Row := ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2216 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2217 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2220 : Erdos1011Row := ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2187,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2191,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2192,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2193,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2199,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2202,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2203,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2204,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2211,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2216,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2217,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2220]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2187, 2191, 2192, 2193, 2199, 2202, 2203, 2204, 2211, 2216, 2217, 2220] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2187_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2187 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2187_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2191_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2191 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2191_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2192_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2192 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2192_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2193_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2193 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2193_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2199_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2199 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2199_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2202_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2202 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2202_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2203_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2203 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2203_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2204_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2204 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2204_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2211_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2211 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2211_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2216_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2216 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2216_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2217_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2217 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2217_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2220_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2220 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2220_sub
end ProofLab.Erdos1011N41
