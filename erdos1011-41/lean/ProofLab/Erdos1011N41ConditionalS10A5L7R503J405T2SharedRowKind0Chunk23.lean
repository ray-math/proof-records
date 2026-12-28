import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row684 : Erdos1011Row := ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row685 : Erdos1011Row := ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row686 : Erdos1011Row := ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row687 : Erdos1011Row := ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row688 : Erdos1011Row := ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row689 : Erdos1011Row := ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row690 : Erdos1011Row := ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row691 : Erdos1011Row := ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row694 : Erdos1011Row := ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row695 : Erdos1011Row := ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row697 : Erdos1011Row := ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row698 : Erdos1011Row := ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row684,n41SharedConditionalS10A5L7R503J405T2Kind0Row685,n41SharedConditionalS10A5L7R503J405T2Kind0Row686,n41SharedConditionalS10A5L7R503J405T2Kind0Row687,n41SharedConditionalS10A5L7R503J405T2Kind0Row688,n41SharedConditionalS10A5L7R503J405T2Kind0Row689,n41SharedConditionalS10A5L7R503J405T2Kind0Row690,n41SharedConditionalS10A5L7R503J405T2Kind0Row691,n41SharedConditionalS10A5L7R503J405T2Kind0Row694,n41SharedConditionalS10A5L7R503J405T2Kind0Row695,n41SharedConditionalS10A5L7R503J405T2Kind0Row697,n41SharedConditionalS10A5L7R503J405T2Kind0Row698]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [684, 685, 686, 687, 688, 689, 690, 691, 694, 695, 697, 698] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row684_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row684 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row684_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row685_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row685 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row685_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row686_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row686 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row686_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row687_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row687 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row687_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row688_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row688 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row688_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row689_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row689 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row689_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row690_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row690 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row690_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row691_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row691 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row691_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row694_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row694 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row694_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row695_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row695 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row695_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row697_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row697 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row697_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row698_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row698 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row698_sub
end ProofLab.Erdos1011N41
