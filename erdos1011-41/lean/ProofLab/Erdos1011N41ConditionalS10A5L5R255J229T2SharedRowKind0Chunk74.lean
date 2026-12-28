import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2094 : Erdos1011Row := ⟨[(78, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2095 : Erdos1011Row := ⟨[(79, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2098 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2099 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2103 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2104 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2105 : Erdos1011Row := ⟨[(78, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2106 : Erdos1011Row := ⟨[(79, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2111 : Erdos1011Row := ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2112 : Erdos1011Row := ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2114 : Erdos1011Row := ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2115 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row2094,n41SharedConditionalS10A5L5R255J229T2Kind0Row2095,n41SharedConditionalS10A5L5R255J229T2Kind0Row2098,n41SharedConditionalS10A5L5R255J229T2Kind0Row2099,n41SharedConditionalS10A5L5R255J229T2Kind0Row2103,n41SharedConditionalS10A5L5R255J229T2Kind0Row2104,n41SharedConditionalS10A5L5R255J229T2Kind0Row2105,n41SharedConditionalS10A5L5R255J229T2Kind0Row2106,n41SharedConditionalS10A5L5R255J229T2Kind0Row2111,n41SharedConditionalS10A5L5R255J229T2Kind0Row2112,n41SharedConditionalS10A5L5R255J229T2Kind0Row2114,n41SharedConditionalS10A5L5R255J229T2Kind0Row2115]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [2094, 2095, 2098, 2099, 2103, 2104, 2105, 2106, 2111, 2112, 2114, 2115] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2094_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2094 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2094_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2095_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2095 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2095_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2098_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2098 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2098_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2099_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2099 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2099_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2103_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2103 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2103_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2104_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2104 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2104_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2105_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2105 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2105_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2106_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2106 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2106_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2111_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2111 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2111_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2112_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2112 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2112_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2114_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2114 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2114_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2115_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2115 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2115_sub
end ProofLab.Erdos1011N41
