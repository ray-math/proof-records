import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row180 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row184 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row189 : Erdos1011Row := ⟨[(26, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row205 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row207 : Erdos1011Row := ⟨[(37, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row219 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row236 : Erdos1011Row := ⟨[(5, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row238 : Erdos1011Row := ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row241 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row242 : Erdos1011Row := ⟨[(57, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row244 : Erdos1011Row := ⟨[(25, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row246 : Erdos1011Row := ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row180,n41SharedConditionalS10A5L7R1013J405T2Kind0Row184,n41SharedConditionalS10A5L7R1013J405T2Kind0Row189,n41SharedConditionalS10A5L7R1013J405T2Kind0Row205,n41SharedConditionalS10A5L7R1013J405T2Kind0Row207,n41SharedConditionalS10A5L7R1013J405T2Kind0Row219,n41SharedConditionalS10A5L7R1013J405T2Kind0Row236,n41SharedConditionalS10A5L7R1013J405T2Kind0Row238,n41SharedConditionalS10A5L7R1013J405T2Kind0Row241,n41SharedConditionalS10A5L7R1013J405T2Kind0Row242,n41SharedConditionalS10A5L7R1013J405T2Kind0Row244,n41SharedConditionalS10A5L7R1013J405T2Kind0Row246]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [180, 184, 189, 205, 207, 219, 236, 238, 241, 242, 244, 246] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row180_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row180 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row180_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row184_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row184 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row184_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row189_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row189 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row189_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row205_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row205 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row205_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row207_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row207 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row207_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row219_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row219 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row219_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row236_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row236 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row236_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row238_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row238 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row238_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row241_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row241 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row241_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row242_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row242 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row242_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row244_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row244 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row244_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row246_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row246 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row246_sub
end ProofLab.Erdos1011N41
