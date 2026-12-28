import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row216 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row232 : Erdos1011Row := ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row234 : Erdos1011Row := ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row237 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row238 : Erdos1011Row := ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row240 : Erdos1011Row := ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row242 : Erdos1011Row := ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row245 : Erdos1011Row := ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row247 : Erdos1011Row := ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row249 : Erdos1011Row := ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row252 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row255 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row216,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row232,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row234,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row237,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row238,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row240,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row242,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row245,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row247,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row249,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row252,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row255]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [216, 232, 234, 237, 238, 240, 242, 245, 247, 249, 252, 255] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row216_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row216 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row216_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row232_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row232 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row232_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row234_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row234 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row234_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row237_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row237 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row237_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row238_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row238 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row238_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row240_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row240 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row240_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row242_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row242 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row242_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row245_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row245 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row245_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row247_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row247 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row247_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row249_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row249 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row249_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row252_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row252 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row252_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row255_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row255 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row255_sub
end ProofLab.Erdos1011N41
