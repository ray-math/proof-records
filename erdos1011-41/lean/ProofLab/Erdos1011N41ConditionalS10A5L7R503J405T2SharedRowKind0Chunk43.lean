import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1107 : Erdos1011Row := ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1110 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1111 : Erdos1011Row := ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1113 : Erdos1011Row := ⟨[(26, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1115 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1116 : Erdos1011Row := ⟨[(68, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1117 : Erdos1011Row := ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1118 : Erdos1011Row := ⟨[(89, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1121 : Erdos1011Row := ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1123 : Erdos1011Row := ⟨[(68, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1124 : Erdos1011Row := ⟨[(69, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1125 : Erdos1011Row := ⟨[(89, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1107,n41SharedConditionalS10A5L7R503J405T2Kind0Row1110,n41SharedConditionalS10A5L7R503J405T2Kind0Row1111,n41SharedConditionalS10A5L7R503J405T2Kind0Row1113,n41SharedConditionalS10A5L7R503J405T2Kind0Row1115,n41SharedConditionalS10A5L7R503J405T2Kind0Row1116,n41SharedConditionalS10A5L7R503J405T2Kind0Row1117,n41SharedConditionalS10A5L7R503J405T2Kind0Row1118,n41SharedConditionalS10A5L7R503J405T2Kind0Row1121,n41SharedConditionalS10A5L7R503J405T2Kind0Row1123,n41SharedConditionalS10A5L7R503J405T2Kind0Row1124,n41SharedConditionalS10A5L7R503J405T2Kind0Row1125]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1107, 1110, 1111, 1113, 1115, 1116, 1117, 1118, 1121, 1123, 1124, 1125] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1107_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1107 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1107_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1110_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1110 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1110_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1111_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1111 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1111_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1113_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1113 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1113_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1115_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1115 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1115_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1116_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1116 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1116_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1117_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1117 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1117_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1118_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1118 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1118_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1121_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1121 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1121_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1123_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1123 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1123_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1124_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1124 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1124_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1125_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1125 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1125_sub
end ProofLab.Erdos1011N41
