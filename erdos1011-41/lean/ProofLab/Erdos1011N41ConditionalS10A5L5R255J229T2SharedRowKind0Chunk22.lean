import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row794 : Erdos1011Row := ⟨[(78, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row797 : Erdos1011Row := ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row799 : Erdos1011Row := ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row801 : Erdos1011Row := ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row803 : Erdos1011Row := ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row805 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row808 : Erdos1011Row := ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row812 : Erdos1011Row := ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row816 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row817 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row819 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row827 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row794,n41SharedConditionalS10A5L5R255J229T2Kind0Row797,n41SharedConditionalS10A5L5R255J229T2Kind0Row799,n41SharedConditionalS10A5L5R255J229T2Kind0Row801,n41SharedConditionalS10A5L5R255J229T2Kind0Row803,n41SharedConditionalS10A5L5R255J229T2Kind0Row805,n41SharedConditionalS10A5L5R255J229T2Kind0Row808,n41SharedConditionalS10A5L5R255J229T2Kind0Row812,n41SharedConditionalS10A5L5R255J229T2Kind0Row816,n41SharedConditionalS10A5L5R255J229T2Kind0Row817,n41SharedConditionalS10A5L5R255J229T2Kind0Row819,n41SharedConditionalS10A5L5R255J229T2Kind0Row827]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [794, 797, 799, 801, 803, 805, 808, 812, 816, 817, 819, 827] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row794_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row794 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row794_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row797_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row797 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row797_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row799_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row799 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row799_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row801_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row801 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row801_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row803_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row803 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row803_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row805_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row805 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row805_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row808_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row808 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row808_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row812_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row812 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row812_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row816_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row816 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row816_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row817_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row817 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row817_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row819_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row819 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row819_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row827_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row827 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row827_sub
end ProofLab.Erdos1011N41
