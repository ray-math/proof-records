import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1060 : Erdos1011Row := ⟨[(89, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1063 : Erdos1011Row := ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1065 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1068 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1069 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1070 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1071 : Erdos1011Row := ⟨[(89, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1074 : Erdos1011Row := ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1076 : Erdos1011Row := ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1078 : Erdos1011Row := ⟨[(89, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1080 : Erdos1011Row := ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1081 : Erdos1011Row := ⟨[(5, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1060,n41SharedConditionalS10A5L7R503J405T2Kind0Row1063,n41SharedConditionalS10A5L7R503J405T2Kind0Row1065,n41SharedConditionalS10A5L7R503J405T2Kind0Row1068,n41SharedConditionalS10A5L7R503J405T2Kind0Row1069,n41SharedConditionalS10A5L7R503J405T2Kind0Row1070,n41SharedConditionalS10A5L7R503J405T2Kind0Row1071,n41SharedConditionalS10A5L7R503J405T2Kind0Row1074,n41SharedConditionalS10A5L7R503J405T2Kind0Row1076,n41SharedConditionalS10A5L7R503J405T2Kind0Row1078,n41SharedConditionalS10A5L7R503J405T2Kind0Row1080,n41SharedConditionalS10A5L7R503J405T2Kind0Row1081]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1060, 1063, 1065, 1068, 1069, 1070, 1071, 1074, 1076, 1078, 1080, 1081] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1060_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1060 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1060_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1063_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1063 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1063_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1065_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1065 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1065_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1068_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1068 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1068_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1069_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1069 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1069_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1070_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1070 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1070_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1071_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1071 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1071_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1074_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1074 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1074_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1076_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1076 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1076_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1078_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1078 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1078_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1080_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1080 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1080_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1081_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1081 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1081_sub
end ProofLab.Erdos1011N41
