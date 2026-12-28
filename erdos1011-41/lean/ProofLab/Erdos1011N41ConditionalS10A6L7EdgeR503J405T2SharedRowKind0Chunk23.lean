import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row692 : Erdos1011Row := ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row694 : Erdos1011Row := ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row695 : Erdos1011Row := ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row696 : Erdos1011Row := ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row697 : Erdos1011Row := ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row698 : Erdos1011Row := ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row700 : Erdos1011Row := ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row701 : Erdos1011Row := ⟨[(5, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row705 : Erdos1011Row := ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row706 : Erdos1011Row := ⟨[(654, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row707 : Erdos1011Row := ⟨[(13, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row708 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row692,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row694,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row695,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row696,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row697,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row698,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row700,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row701,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row705,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row706,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row707,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row708]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [692, 694, 695, 696, 697, 698, 700, 701, 705, 706, 707, 708] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row692_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row692 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row692_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row694_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row694 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row694_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row695_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row695 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row695_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row696_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row696 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row696_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row697_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row697 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row697_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row698_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row698 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row698_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row700_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row700 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row700_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row701_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row701 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row701_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row705_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row705 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row705_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row706_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row706 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row706_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row707_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row707 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row707_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row708_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row708 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row708_sub
end ProofLab.Erdos1011N41
