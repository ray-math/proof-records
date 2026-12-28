import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row581 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row583 : Erdos1011Row := ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row584 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row586 : Erdos1011Row := ⟨[(58, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row589 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row591 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row592 : Erdos1011Row := ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row593 : Erdos1011Row := ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row595 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row596 : Erdos1011Row := ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row597 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row600 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row581,n41SharedConditionalS10A5L5R509J229T2Kind0Row583,n41SharedConditionalS10A5L5R509J229T2Kind0Row584,n41SharedConditionalS10A5L5R509J229T2Kind0Row586,n41SharedConditionalS10A5L5R509J229T2Kind0Row589,n41SharedConditionalS10A5L5R509J229T2Kind0Row591,n41SharedConditionalS10A5L5R509J229T2Kind0Row592,n41SharedConditionalS10A5L5R509J229T2Kind0Row593,n41SharedConditionalS10A5L5R509J229T2Kind0Row595,n41SharedConditionalS10A5L5R509J229T2Kind0Row596,n41SharedConditionalS10A5L5R509J229T2Kind0Row597,n41SharedConditionalS10A5L5R509J229T2Kind0Row600]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [581, 583, 584, 586, 589, 591, 592, 593, 595, 596, 597, 600] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row581_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row581 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row581_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row583_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row583 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row583_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row584_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row584 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row584_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row586_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row586 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row586_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row589_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row589 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row589_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row591_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row591 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row591_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row592_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row592 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row592_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row593_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row593 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row593_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row595_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row595 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row595_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row596_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row596 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row596_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row597_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row597 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row597_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row600_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row600 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row600_sub
end ProofLab.Erdos1011N41
