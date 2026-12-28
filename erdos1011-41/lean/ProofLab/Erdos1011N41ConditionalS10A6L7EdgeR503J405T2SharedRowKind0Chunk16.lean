import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row542 : Erdos1011Row := ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row543 : Erdos1011Row := ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row546 : Erdos1011Row := ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row547 : Erdos1011Row := ⟨[(5, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row551 : Erdos1011Row := ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row552 : Erdos1011Row := ⟨[(38, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row553 : Erdos1011Row := ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row554 : Erdos1011Row := ⟨[(58, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row559 : Erdos1011Row := ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row560 : Erdos1011Row := ⟨[(18, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row562 : Erdos1011Row := ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row563 : Erdos1011Row := ⟨[(38, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row542,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row543,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row546,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row547,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row551,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row552,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row553,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row554,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row559,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row560,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row562,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row563]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [542, 543, 546, 547, 551, 552, 553, 554, 559, 560, 562, 563] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row542_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row542 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row542_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row543_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row543 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row543_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row546_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row546 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row546_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row547_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row547 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row547_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row551_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row551 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row551_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row552_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row552 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row552_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row553_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row553 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row553_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row554_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row554 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row554_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row559_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row559 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row559_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row560_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row560 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row560_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row562_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row562 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row562_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row563_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row563 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row563_sub
end ProofLab.Erdos1011N41
