import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row761 : Erdos1011Row := ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row762 : Erdos1011Row := ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row767 : Erdos1011Row := ⟨[(8, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row768 : Erdos1011Row := ⟨[(78, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row770 : Erdos1011Row := ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row775 : Erdos1011Row := ⟨[(28, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row776 : Erdos1011Row := ⟨[(78, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row780 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row782 : Erdos1011Row := ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row783 : Erdos1011Row := ⟨[(78, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row785 : Erdos1011Row := ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row787 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row761,n41SharedConditionalS10A5L5R509J229T2Kind0Row762,n41SharedConditionalS10A5L5R509J229T2Kind0Row767,n41SharedConditionalS10A5L5R509J229T2Kind0Row768,n41SharedConditionalS10A5L5R509J229T2Kind0Row770,n41SharedConditionalS10A5L5R509J229T2Kind0Row775,n41SharedConditionalS10A5L5R509J229T2Kind0Row776,n41SharedConditionalS10A5L5R509J229T2Kind0Row780,n41SharedConditionalS10A5L5R509J229T2Kind0Row782,n41SharedConditionalS10A5L5R509J229T2Kind0Row783,n41SharedConditionalS10A5L5R509J229T2Kind0Row785,n41SharedConditionalS10A5L5R509J229T2Kind0Row787]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [761, 762, 767, 768, 770, 775, 776, 780, 782, 783, 785, 787] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row761_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row761 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row761_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row762_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row762 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row762_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row767_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row767 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row767_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row768_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row768 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row768_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row770_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row770 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row770_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row775_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row775 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row775_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row776_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row776 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row776_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row780_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row780 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row780_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row782_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row782 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row782_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row783_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row783 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row783_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row785_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row785 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row785_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row787_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row787 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row787_sub
end ProofLab.Erdos1011N41
