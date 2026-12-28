import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row744 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row747 : Erdos1011Row := ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row748 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row751 : Erdos1011Row := ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row752 : Erdos1011Row := ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row754 : Erdos1011Row := ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row755 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row756 : Erdos1011Row := ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row757 : Erdos1011Row := ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row760 : Erdos1011Row := ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row761 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row762 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row744,n41SharedConditionalS10A5L7R503J405T2Kind0Row747,n41SharedConditionalS10A5L7R503J405T2Kind0Row748,n41SharedConditionalS10A5L7R503J405T2Kind0Row751,n41SharedConditionalS10A5L7R503J405T2Kind0Row752,n41SharedConditionalS10A5L7R503J405T2Kind0Row754,n41SharedConditionalS10A5L7R503J405T2Kind0Row755,n41SharedConditionalS10A5L7R503J405T2Kind0Row756,n41SharedConditionalS10A5L7R503J405T2Kind0Row757,n41SharedConditionalS10A5L7R503J405T2Kind0Row760,n41SharedConditionalS10A5L7R503J405T2Kind0Row761,n41SharedConditionalS10A5L7R503J405T2Kind0Row762]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [744, 747, 748, 751, 752, 754, 755, 756, 757, 760, 761, 762] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row744_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row744 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row744_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row747_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row747 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row747_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row748_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row748 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row748_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row751_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row751 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row751_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row752_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row752 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row752_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row754_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row754 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row754_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row755_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row755 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row755_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row756_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row756 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row756_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row757_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row757 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row757_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row760_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row760 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row760_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row761_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row761 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row761_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row762_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row762 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row762_sub
end ProofLab.Erdos1011N41
