import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row740 : Erdos1011Row := ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row743 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row744 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row746 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row747 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row748 : Erdos1011Row := ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row750 : Erdos1011Row := ⟨[(58, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row751 : Erdos1011Row := ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row756 : Erdos1011Row := ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row757 : Erdos1011Row := ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row758 : Erdos1011Row := ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row759 : Erdos1011Row := ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row740,n41SharedConditionalS10A5L5R509J229T2Kind0Row743,n41SharedConditionalS10A5L5R509J229T2Kind0Row744,n41SharedConditionalS10A5L5R509J229T2Kind0Row746,n41SharedConditionalS10A5L5R509J229T2Kind0Row747,n41SharedConditionalS10A5L5R509J229T2Kind0Row748,n41SharedConditionalS10A5L5R509J229T2Kind0Row750,n41SharedConditionalS10A5L5R509J229T2Kind0Row751,n41SharedConditionalS10A5L5R509J229T2Kind0Row756,n41SharedConditionalS10A5L5R509J229T2Kind0Row757,n41SharedConditionalS10A5L5R509J229T2Kind0Row758,n41SharedConditionalS10A5L5R509J229T2Kind0Row759]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [740, 743, 744, 746, 747, 748, 750, 751, 756, 757, 758, 759] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row740_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row740 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row740_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row743_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row743 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row743_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row744_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row744 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row744_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row746_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row746 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row746_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row747_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row747 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row747_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row748_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row748 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row748_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row750_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row750 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row750_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row751_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row751 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row751_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row756_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row756 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row756_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row757_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row757 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row757_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row758_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row758 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row758_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row759_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row759 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row759_sub
end ProofLab.Erdos1011N41
