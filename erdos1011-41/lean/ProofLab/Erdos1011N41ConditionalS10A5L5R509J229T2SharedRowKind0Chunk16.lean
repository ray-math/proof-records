import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row602 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row603 : Erdos1011Row := ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row604 : Erdos1011Row := ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row608 : Erdos1011Row := ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row609 : Erdos1011Row := ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row610 : Erdos1011Row := ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row611 : Erdos1011Row := ⟨[(58, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row616 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row617 : Erdos1011Row := ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row619 : Erdos1011Row := ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row621 : Erdos1011Row := ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row624 : Erdos1011Row := ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row602,n41SharedConditionalS10A5L5R509J229T2Kind0Row603,n41SharedConditionalS10A5L5R509J229T2Kind0Row604,n41SharedConditionalS10A5L5R509J229T2Kind0Row608,n41SharedConditionalS10A5L5R509J229T2Kind0Row609,n41SharedConditionalS10A5L5R509J229T2Kind0Row610,n41SharedConditionalS10A5L5R509J229T2Kind0Row611,n41SharedConditionalS10A5L5R509J229T2Kind0Row616,n41SharedConditionalS10A5L5R509J229T2Kind0Row617,n41SharedConditionalS10A5L5R509J229T2Kind0Row619,n41SharedConditionalS10A5L5R509J229T2Kind0Row621,n41SharedConditionalS10A5L5R509J229T2Kind0Row624]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [602, 603, 604, 608, 609, 610, 611, 616, 617, 619, 621, 624] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row602_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row602 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row602_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row603_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row603 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row603_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row604_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row604 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row604_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row608_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row608 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row608_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row609_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row609 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row609_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row610_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row610 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row610_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row611_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row611 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row611_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row616_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row616 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row616_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row617_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row617 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row617_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row619_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row619 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row619_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row621_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row621 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row621_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row624_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row624 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row624_sub
end ProofLab.Erdos1011N41
