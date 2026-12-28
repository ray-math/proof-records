import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row598 : Erdos1011Row := ⟨[(37, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row599 : Erdos1011Row := ⟨[(38, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row600 : Erdos1011Row := ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row601 : Erdos1011Row := ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row607 : Erdos1011Row := ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row608 : Erdos1011Row := ⟨[(68, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row611 : Erdos1011Row := ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row612 : Erdos1011Row := ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row613 : Erdos1011Row := ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row614 : Erdos1011Row := ⟨[(18, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row618 : Erdos1011Row := ⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row619 : Erdos1011Row := ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row598,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row599,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row600,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row601,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row607,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row608,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row611,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row612,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row613,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row614,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row618,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row619]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [598, 599, 600, 601, 607, 608, 611, 612, 613, 614, 618, 619] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row598_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row598 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row598_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row599_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row599 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row599_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row600_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row600 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row600_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row601_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row601 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row601_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row607_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row607 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row607_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row608_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row608 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row608_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row611_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row611 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row611_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row612_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row612 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row612_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row613_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row613 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row613_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row614_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row614 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row614_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row618_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row618 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row618_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row619_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row619 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row619_sub
end ProofLab.Erdos1011N41
