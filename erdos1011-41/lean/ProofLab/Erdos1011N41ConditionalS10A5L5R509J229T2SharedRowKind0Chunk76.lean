import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2065 : Erdos1011Row := ⟨[(78, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2066 : Erdos1011Row := ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2069 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2070 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2074 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2075 : Erdos1011Row := ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2076 : Erdos1011Row := ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2077 : Erdos1011Row := ⟨[(79, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2082 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2083 : Erdos1011Row := ⟨[(78, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2084 : Erdos1011Row := ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row2089 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row2065,n41SharedConditionalS10A5L5R509J229T2Kind0Row2066,n41SharedConditionalS10A5L5R509J229T2Kind0Row2069,n41SharedConditionalS10A5L5R509J229T2Kind0Row2070,n41SharedConditionalS10A5L5R509J229T2Kind0Row2074,n41SharedConditionalS10A5L5R509J229T2Kind0Row2075,n41SharedConditionalS10A5L5R509J229T2Kind0Row2076,n41SharedConditionalS10A5L5R509J229T2Kind0Row2077,n41SharedConditionalS10A5L5R509J229T2Kind0Row2082,n41SharedConditionalS10A5L5R509J229T2Kind0Row2083,n41SharedConditionalS10A5L5R509J229T2Kind0Row2084,n41SharedConditionalS10A5L5R509J229T2Kind0Row2089]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [2065, 2066, 2069, 2070, 2074, 2075, 2076, 2077, 2082, 2083, 2084, 2089] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2065_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2065 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2065_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2066_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2066 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2066_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2069_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2069 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2069_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2070_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2070 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2070_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2074_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2074 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2074_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2075_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2075 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2075_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2076_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2076 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2076_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2077_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2077 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2077_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2082_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2082 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2082_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2083_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2083 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2083_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2084_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2084 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2084_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row2089_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row2089 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row2089_sub
end ProofLab.Erdos1011N41
