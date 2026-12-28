import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2112 : Erdos1011Row := ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2113 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2114 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2117 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2118 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2119 : Erdos1011Row := ⟨[(48, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2120 : Erdos1011Row := ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2133 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2134 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2136 : Erdos1011Row := ⟨[(49, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2181 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2182 : Erdos1011Row := ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2112,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2113,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2114,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2117,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2118,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2119,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2120,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2133,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2134,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2136,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2181,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2182]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2112, 2113, 2114, 2117, 2118, 2119, 2120, 2133, 2134, 2136, 2181, 2182] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2112_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2112 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2112_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2113_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2113 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2113_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2114_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2114 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2114_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2117_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2117 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2117_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2118_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2118 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2118_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2119_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2119 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2119_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2120_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2120 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2120_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2133_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2133 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2133_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2134_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2134 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2134_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2136_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2136 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2136_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2181_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2181 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2181_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2182_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2182 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2182_sub
end ProofLab.Erdos1011N41
