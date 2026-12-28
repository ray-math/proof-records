import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row674 : Erdos1011Row := ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row676 : Erdos1011Row := ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row677 : Erdos1011Row := ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row681 : Erdos1011Row := ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row682 : Erdos1011Row := ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row688 : Erdos1011Row := ⟨[(648, (1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row689 : Erdos1011Row := ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row690 : Erdos1011Row := ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row691 : Erdos1011Row := ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row694 : Erdos1011Row := ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row695 : Erdos1011Row := ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row696 : Erdos1011Row := ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row674,n41SharedConditionalS10A5L7R1013J405T2Kind0Row676,n41SharedConditionalS10A5L7R1013J405T2Kind0Row677,n41SharedConditionalS10A5L7R1013J405T2Kind0Row681,n41SharedConditionalS10A5L7R1013J405T2Kind0Row682,n41SharedConditionalS10A5L7R1013J405T2Kind0Row688,n41SharedConditionalS10A5L7R1013J405T2Kind0Row689,n41SharedConditionalS10A5L7R1013J405T2Kind0Row690,n41SharedConditionalS10A5L7R1013J405T2Kind0Row691,n41SharedConditionalS10A5L7R1013J405T2Kind0Row694,n41SharedConditionalS10A5L7R1013J405T2Kind0Row695,n41SharedConditionalS10A5L7R1013J405T2Kind0Row696]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [674, 676, 677, 681, 682, 688, 689, 690, 691, 694, 695, 696] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row674_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row674 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row674_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row676_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row676 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row676_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row677_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row677 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row677_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row681_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row681 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row681_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row682_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row682 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row682_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row688_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row688 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row688_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row689_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row689 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row689_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row690_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row690 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row690_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row691_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row691 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row691_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row694_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row694 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row694_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row695_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row695 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row695_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row696_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row696 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row696_sub
end ProofLab.Erdos1011N41
