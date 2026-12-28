import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row115 : Erdos1011Row := ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row116 : Erdos1011Row := ⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row118 : Erdos1011Row := ⟨[(68, (1 : Int)), (69, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row119 : Erdos1011Row := ⟨[(78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row125 : Erdos1011Row := ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (69, (-1 : Int)), (79, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row150 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row160 : Erdos1011Row := ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row163 : Erdos1011Row := ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row180 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row182 : Erdos1011Row := ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row185 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row113,n41SharedConditionalS10A5L5R509J229T2Kind0Row115,n41SharedConditionalS10A5L5R509J229T2Kind0Row116,n41SharedConditionalS10A5L5R509J229T2Kind0Row118,n41SharedConditionalS10A5L5R509J229T2Kind0Row119,n41SharedConditionalS10A5L5R509J229T2Kind0Row125,n41SharedConditionalS10A5L5R509J229T2Kind0Row150,n41SharedConditionalS10A5L5R509J229T2Kind0Row160,n41SharedConditionalS10A5L5R509J229T2Kind0Row163,n41SharedConditionalS10A5L5R509J229T2Kind0Row180,n41SharedConditionalS10A5L5R509J229T2Kind0Row182,n41SharedConditionalS10A5L5R509J229T2Kind0Row185]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [113, 115, 116, 118, 119, 125, 150, 160, 163, 180, 182, 185] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row113_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row113 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row113_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row115_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row115 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row115_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row116_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row116 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row116_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row118_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row118 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row118_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row119_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row119 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row119_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row125_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row125 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row125_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row150_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row150 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row150_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row160_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row160 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row160_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row163_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row163 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row163_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row180_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row180 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row180_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row182_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row182 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row182_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row185_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row185 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row185_sub
end ProofLab.Erdos1011N41
