import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1151 : Erdos1011Row := ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1153 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1154 : Erdos1011Row := ⟨[(89, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1157 : Erdos1011Row := ⟨[(26, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1159 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1162 : Erdos1011Row := ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1164 : Erdos1011Row := ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1165 : Erdos1011Row := ⟨[(89, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1173 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1175 : Erdos1011Row := ⟨[(79, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1176 : Erdos1011Row := ⟨[(89, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1178 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1151,n41SharedConditionalS10A5L7R503J405T2Kind0Row1153,n41SharedConditionalS10A5L7R503J405T2Kind0Row1154,n41SharedConditionalS10A5L7R503J405T2Kind0Row1157,n41SharedConditionalS10A5L7R503J405T2Kind0Row1159,n41SharedConditionalS10A5L7R503J405T2Kind0Row1162,n41SharedConditionalS10A5L7R503J405T2Kind0Row1164,n41SharedConditionalS10A5L7R503J405T2Kind0Row1165,n41SharedConditionalS10A5L7R503J405T2Kind0Row1173,n41SharedConditionalS10A5L7R503J405T2Kind0Row1175,n41SharedConditionalS10A5L7R503J405T2Kind0Row1176,n41SharedConditionalS10A5L7R503J405T2Kind0Row1178]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1151, 1153, 1154, 1157, 1159, 1162, 1164, 1165, 1173, 1175, 1176, 1178] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1151_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1151 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1151_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1153_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1153 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1153_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1154_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1154 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1154_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1157_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1157 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1157_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1159_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1159 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1159_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1162_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1162 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1162_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1164_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1164 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1164_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1165_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1165 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1165_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1173_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1173 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1173_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1175_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1175 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1175_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1176_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1176 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1176_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1178_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1178 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1178_sub
end ProofLab.Erdos1011N41
