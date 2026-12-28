import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row646 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row647 : Erdos1011Row := ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row648 : Erdos1011Row := ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row650 : Erdos1011Row := ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row651 : Erdos1011Row := ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row654 : Erdos1011Row := ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row655 : Erdos1011Row := ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row656 : Erdos1011Row := ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row657 : Erdos1011Row := ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row658 : Erdos1011Row := ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row661 : Erdos1011Row := ⟨[(9, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row662 : Erdos1011Row := ⟨[(49, (1 : Int)), (629, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row646,n41SharedConditionalS10A5L7R503J405T2Kind0Row647,n41SharedConditionalS10A5L7R503J405T2Kind0Row648,n41SharedConditionalS10A5L7R503J405T2Kind0Row650,n41SharedConditionalS10A5L7R503J405T2Kind0Row651,n41SharedConditionalS10A5L7R503J405T2Kind0Row654,n41SharedConditionalS10A5L7R503J405T2Kind0Row655,n41SharedConditionalS10A5L7R503J405T2Kind0Row656,n41SharedConditionalS10A5L7R503J405T2Kind0Row657,n41SharedConditionalS10A5L7R503J405T2Kind0Row658,n41SharedConditionalS10A5L7R503J405T2Kind0Row661,n41SharedConditionalS10A5L7R503J405T2Kind0Row662]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [646, 647, 648, 650, 651, 654, 655, 656, 657, 658, 661, 662] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row646_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row646 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row646_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row647_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row647 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row647_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row648_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row648 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row648_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row650_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row650 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row650_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row651_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row651 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row651_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row654_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row654 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row654_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row655_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row655 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row655_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row656_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row656 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row656_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row657_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row657 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row657_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row658_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row658 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row658_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row661_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row661 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row661_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row662_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row662 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row662_sub
end ProofLab.Erdos1011N41
