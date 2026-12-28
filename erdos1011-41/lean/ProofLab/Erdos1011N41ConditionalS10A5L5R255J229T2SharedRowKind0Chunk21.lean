import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row758 : Erdos1011Row := ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row761 : Erdos1011Row := ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row762 : Erdos1011Row := ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row767 : Erdos1011Row := ⟨[(8, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row770 : Erdos1011Row := ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row772 : Erdos1011Row := ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row780 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row785 : Erdos1011Row := ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row787 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row789 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row791 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row792 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row758,n41SharedConditionalS10A5L5R255J229T2Kind0Row761,n41SharedConditionalS10A5L5R255J229T2Kind0Row762,n41SharedConditionalS10A5L5R255J229T2Kind0Row767,n41SharedConditionalS10A5L5R255J229T2Kind0Row770,n41SharedConditionalS10A5L5R255J229T2Kind0Row772,n41SharedConditionalS10A5L5R255J229T2Kind0Row780,n41SharedConditionalS10A5L5R255J229T2Kind0Row785,n41SharedConditionalS10A5L5R255J229T2Kind0Row787,n41SharedConditionalS10A5L5R255J229T2Kind0Row789,n41SharedConditionalS10A5L5R255J229T2Kind0Row791,n41SharedConditionalS10A5L5R255J229T2Kind0Row792]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [758, 761, 762, 767, 770, 772, 780, 785, 787, 789, 791, 792] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row758_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row758 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row758_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row761_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row761 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row761_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row762_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row762 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row762_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row767_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row767 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row767_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row770_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row770 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row770_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row772_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row772 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row772_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row780_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row780 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row780_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row785_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row785 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row785_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row787_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row787 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row787_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row789_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row789 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row789_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row791_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row791 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row791_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row792_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row792 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row792_sub
end ProofLab.Erdos1011N41
