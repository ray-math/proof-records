import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row110 : Erdos1011Row := ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row111 : Erdos1011Row := ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row114 : Erdos1011Row := ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row115 : Erdos1011Row := ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row117 : Erdos1011Row := ⟨[(67, (1 : Int)), (69, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row118 : Erdos1011Row := ⟨[(68, (1 : Int)), (69, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row120 : Erdos1011Row := ⟨[(2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row127 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row137 : Erdos1011Row := ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row158 : Erdos1011Row := ⟨[(5, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row159 : Erdos1011Row := ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row161 : Erdos1011Row := ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row110,n41SharedConditionalS10A5L7R503J405T2Kind0Row111,n41SharedConditionalS10A5L7R503J405T2Kind0Row114,n41SharedConditionalS10A5L7R503J405T2Kind0Row115,n41SharedConditionalS10A5L7R503J405T2Kind0Row117,n41SharedConditionalS10A5L7R503J405T2Kind0Row118,n41SharedConditionalS10A5L7R503J405T2Kind0Row120,n41SharedConditionalS10A5L7R503J405T2Kind0Row127,n41SharedConditionalS10A5L7R503J405T2Kind0Row137,n41SharedConditionalS10A5L7R503J405T2Kind0Row158,n41SharedConditionalS10A5L7R503J405T2Kind0Row159,n41SharedConditionalS10A5L7R503J405T2Kind0Row161]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [110, 111, 114, 115, 117, 118, 120, 127, 137, 158, 159, 161] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row110_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row110 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row110_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row111_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row111 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row111_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row114_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row114 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row114_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row115_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row115 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row115_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row117_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row117 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row117_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row118_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row118 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row118_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row120_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row120 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row120_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row127_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row127 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row127_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row137_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row137 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row137_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row158_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row158 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row158_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row159_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row159 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row159_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row161_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row161 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row161_sub
end ProofLab.Erdos1011N41
