import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1128 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1129 : Erdos1011Row := ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1132 : Erdos1011Row := ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1134 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1135 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1136 : Erdos1011Row := ⟨[(89, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1140 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1142 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1143 : Erdos1011Row := ⟨[(89, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1145 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1146 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1147 : Erdos1011Row := ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1128,n41SharedConditionalS10A5L7R503J405T2Kind0Row1129,n41SharedConditionalS10A5L7R503J405T2Kind0Row1132,n41SharedConditionalS10A5L7R503J405T2Kind0Row1134,n41SharedConditionalS10A5L7R503J405T2Kind0Row1135,n41SharedConditionalS10A5L7R503J405T2Kind0Row1136,n41SharedConditionalS10A5L7R503J405T2Kind0Row1140,n41SharedConditionalS10A5L7R503J405T2Kind0Row1142,n41SharedConditionalS10A5L7R503J405T2Kind0Row1143,n41SharedConditionalS10A5L7R503J405T2Kind0Row1145,n41SharedConditionalS10A5L7R503J405T2Kind0Row1146,n41SharedConditionalS10A5L7R503J405T2Kind0Row1147]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1128, 1129, 1132, 1134, 1135, 1136, 1140, 1142, 1143, 1145, 1146, 1147] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1128_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1128 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1128_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1129_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1129 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1129_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1132_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1132 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1132_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1134_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1134 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1134_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1135_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1135 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1135_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1136_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1136 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1136_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1140_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1140 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1140_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1142_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1142 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1142_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1143_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1143 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1143_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1145_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1145 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1145_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1146_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1146 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1146_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1147_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1147 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1147_sub
end ProofLab.Erdos1011N41
