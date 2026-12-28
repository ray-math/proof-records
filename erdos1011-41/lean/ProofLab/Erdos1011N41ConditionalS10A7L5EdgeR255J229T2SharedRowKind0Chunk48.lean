import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2221 : Erdos1011Row := ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2222 : Erdos1011Row := ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2231 : Erdos1011Row := ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2233 : Erdos1011Row := ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2256 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2257 : Erdos1011Row := ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2281 : Erdos1011Row := ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2282 : Erdos1011Row := ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2285 : Erdos1011Row := ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2286 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2294 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2295 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2221,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2222,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2231,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2233,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2256,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2257,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2281,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2282,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2285,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2286,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2294,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2295]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2221, 2222, 2231, 2233, 2256, 2257, 2281, 2282, 2285, 2286, 2294, 2295] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2221_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2221 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2221_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2222_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2222 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2222_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2231_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2231 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2231_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2233_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2233 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2233_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2256_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2256 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2256_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2257_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2257 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2257_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2281_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2281 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2281_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2282_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2282 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2282_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2285_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2285 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2285_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2286_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2286 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2286_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2294_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2294 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2294_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2295_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2295 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2295_sub
end ProofLab.Erdos1011N41
