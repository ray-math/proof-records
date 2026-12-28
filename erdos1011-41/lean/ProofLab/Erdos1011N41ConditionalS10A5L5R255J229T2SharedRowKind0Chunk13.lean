import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row505 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row506 : Erdos1011Row := ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row507 : Erdos1011Row := ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row508 : Erdos1011Row := ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row509 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row518 : Erdos1011Row := ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row520 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row528 : Erdos1011Row := ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row533 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row536 : Erdos1011Row := ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row538 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row539 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row505,n41SharedConditionalS10A5L5R255J229T2Kind0Row506,n41SharedConditionalS10A5L5R255J229T2Kind0Row507,n41SharedConditionalS10A5L5R255J229T2Kind0Row508,n41SharedConditionalS10A5L5R255J229T2Kind0Row509,n41SharedConditionalS10A5L5R255J229T2Kind0Row518,n41SharedConditionalS10A5L5R255J229T2Kind0Row520,n41SharedConditionalS10A5L5R255J229T2Kind0Row528,n41SharedConditionalS10A5L5R255J229T2Kind0Row533,n41SharedConditionalS10A5L5R255J229T2Kind0Row536,n41SharedConditionalS10A5L5R255J229T2Kind0Row538,n41SharedConditionalS10A5L5R255J229T2Kind0Row539]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [505, 506, 507, 508, 509, 518, 520, 528, 533, 536, 538, 539] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row505_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row505 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row505_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row506_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row506 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row506_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row507_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row507 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row507_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row508_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row508 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row508_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row509_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row509 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row509_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row518_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row518 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row518_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row520_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row520 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row520_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row528_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row528 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row528_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row533_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row533 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row533_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row536_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row536 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row536_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row538_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row538 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row538_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row539_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row539 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row539_sub
end ProofLab.Erdos1011N41
