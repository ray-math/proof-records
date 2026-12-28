import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1162 : Erdos1011Row := ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1163 : Erdos1011Row := ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1164 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1165 : Erdos1011Row := ⟨[(89, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1168 : Erdos1011Row := ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1169 : Erdos1011Row := ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1173 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1175 : Erdos1011Row := ⟨[(79, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1182 : Erdos1011Row := ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1183 : Erdos1011Row := ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1187 : Erdos1011Row := ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1189 : Erdos1011Row := ⟨[(79, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1162,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1163,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1164,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1165,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1168,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1169,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1173,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1175,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1182,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1183,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1187,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1189]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1162, 1163, 1164, 1165, 1168, 1169, 1173, 1175, 1182, 1183, 1187, 1189] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1162_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1162 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1162_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1163_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1163 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1163_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1164_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1164 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1164_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1165_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1165 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1165_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1168_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1168 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1168_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1169_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1169 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1169_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1173_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1173 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1173_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1175_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1175 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1175_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1182_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1182 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1182_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1183_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1183 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1183_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1187_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1187 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1187_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1189_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1189 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1189_sub
end ProofLab.Erdos1011N41
