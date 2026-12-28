import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row650 : Erdos1011Row := ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row651 : Erdos1011Row := ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row652 : Erdos1011Row := ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row653 : Erdos1011Row := ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row654 : Erdos1011Row := ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row659 : Erdos1011Row := ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row660 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row661 : Erdos1011Row := ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row662 : Erdos1011Row := ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row674 : Erdos1011Row := ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row675 : Erdos1011Row := ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row676 : Erdos1011Row := ⟨[(645, (1 : Int)), (5, (-1 : Int)), (9, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row650,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row651,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row652,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row653,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row654,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row659,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row660,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row661,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row662,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row674,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row675,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row676]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [650, 651, 652, 653, 654, 659, 660, 661, 662, 674, 675, 676] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row650_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row650 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row650_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row651_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row651 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row651_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row652_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row652 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row652_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row653_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row653 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row653_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row654_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row654 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row654_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row659_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row659 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row659_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row660_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row660 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row660_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row661_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row661 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row661_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row662_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row662 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row662_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row674_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row674 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row674_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row675_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row675 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row675_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row676_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row676 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row676_sub
end ProofLab.Erdos1011N41
