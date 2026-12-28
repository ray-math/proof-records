import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1083 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1085 : Erdos1011Row := ⟨[(38, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1087 : Erdos1011Row := ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1089 : Erdos1011Row := ⟨[(89, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1093 : Erdos1011Row := ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1096 : Erdos1011Row := ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1098 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1100 : Erdos1011Row := ⟨[(89, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1102 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1103 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1104 : Erdos1011Row := ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1106 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1083,n41SharedConditionalS10A5L7R503J405T2Kind0Row1085,n41SharedConditionalS10A5L7R503J405T2Kind0Row1087,n41SharedConditionalS10A5L7R503J405T2Kind0Row1089,n41SharedConditionalS10A5L7R503J405T2Kind0Row1093,n41SharedConditionalS10A5L7R503J405T2Kind0Row1096,n41SharedConditionalS10A5L7R503J405T2Kind0Row1098,n41SharedConditionalS10A5L7R503J405T2Kind0Row1100,n41SharedConditionalS10A5L7R503J405T2Kind0Row1102,n41SharedConditionalS10A5L7R503J405T2Kind0Row1103,n41SharedConditionalS10A5L7R503J405T2Kind0Row1104,n41SharedConditionalS10A5L7R503J405T2Kind0Row1106]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1083, 1085, 1087, 1089, 1093, 1096, 1098, 1100, 1102, 1103, 1104, 1106] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1083_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1083 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1083_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1085_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1085 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1085_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1087_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1087 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1087_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1089_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1089 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1089_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1093_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1093 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1093_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1096_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1096 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1096_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1098_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1098 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1098_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1100_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1100 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1100_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1102_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1102 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1102_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1103_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1103 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1103_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1104_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1104 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1104_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1106_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1106 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1106_sub
end ProofLab.Erdos1011N41
