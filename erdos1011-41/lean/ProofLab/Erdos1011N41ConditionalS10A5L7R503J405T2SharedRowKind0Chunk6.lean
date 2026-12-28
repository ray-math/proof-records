import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row205 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row207 : Erdos1011Row := ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row219 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row220 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row236 : Erdos1011Row := ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row238 : Erdos1011Row := ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row241 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row242 : Erdos1011Row := ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row244 : Erdos1011Row := ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row246 : Erdos1011Row := ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row249 : Erdos1011Row := ⟨[(5, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row251 : Erdos1011Row := ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row205,n41SharedConditionalS10A5L7R503J405T2Kind0Row207,n41SharedConditionalS10A5L7R503J405T2Kind0Row219,n41SharedConditionalS10A5L7R503J405T2Kind0Row220,n41SharedConditionalS10A5L7R503J405T2Kind0Row236,n41SharedConditionalS10A5L7R503J405T2Kind0Row238,n41SharedConditionalS10A5L7R503J405T2Kind0Row241,n41SharedConditionalS10A5L7R503J405T2Kind0Row242,n41SharedConditionalS10A5L7R503J405T2Kind0Row244,n41SharedConditionalS10A5L7R503J405T2Kind0Row246,n41SharedConditionalS10A5L7R503J405T2Kind0Row249,n41SharedConditionalS10A5L7R503J405T2Kind0Row251]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [205, 207, 219, 220, 236, 238, 241, 242, 244, 246, 249, 251] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row205_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row205 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row205_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row207_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row207 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row207_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row219_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row219 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row219_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row220_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row220 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row220_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row236_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row236 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row236_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row238_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row238 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row238_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row241_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row241 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row241_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row242_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row242 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row242_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row244_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row244 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row244_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row246_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row246 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row246_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row249_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row249 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row249_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row251_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row251 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row251_sub
end ProofLab.Erdos1011N41
