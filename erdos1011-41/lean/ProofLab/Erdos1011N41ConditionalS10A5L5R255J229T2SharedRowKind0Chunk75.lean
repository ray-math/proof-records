import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2116 : Erdos1011Row := ⟨[(78, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2117 : Erdos1011Row := ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2120 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2121 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2125 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2126 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2127 : Erdos1011Row := ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2128 : Erdos1011Row := ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2131 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2136 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2137 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2138 : Erdos1011Row := ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row2116,n41SharedConditionalS10A5L5R255J229T2Kind0Row2117,n41SharedConditionalS10A5L5R255J229T2Kind0Row2120,n41SharedConditionalS10A5L5R255J229T2Kind0Row2121,n41SharedConditionalS10A5L5R255J229T2Kind0Row2125,n41SharedConditionalS10A5L5R255J229T2Kind0Row2126,n41SharedConditionalS10A5L5R255J229T2Kind0Row2127,n41SharedConditionalS10A5L5R255J229T2Kind0Row2128,n41SharedConditionalS10A5L5R255J229T2Kind0Row2131,n41SharedConditionalS10A5L5R255J229T2Kind0Row2136,n41SharedConditionalS10A5L5R255J229T2Kind0Row2137,n41SharedConditionalS10A5L5R255J229T2Kind0Row2138]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [2116, 2117, 2120, 2121, 2125, 2126, 2127, 2128, 2131, 2136, 2137, 2138] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2116_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2116 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2116_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2117_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2117 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2117_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2120_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2120 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2120_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2121_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2121 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2121_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2125_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2125 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2125_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2126_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2126 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2126_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2127_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2127 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2127_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2128_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2128 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2128_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2131_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2131 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2131_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2136_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2136 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2136_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2137_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2137 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2137_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2138_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2138 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2138_sub
end ProofLab.Erdos1011N41
