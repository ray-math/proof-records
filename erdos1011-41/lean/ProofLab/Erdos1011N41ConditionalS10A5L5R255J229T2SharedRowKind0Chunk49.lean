import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1463 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1467 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1469 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1473 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1476 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1477 : Erdos1011Row := ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1481 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1484 : Erdos1011Row := ⟨[(79, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1489 : Erdos1011Row := ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1492 : Erdos1011Row := ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1494 : Erdos1011Row := ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1495 : Erdos1011Row := ⟨[(79, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1463,n41SharedConditionalS10A5L5R255J229T2Kind0Row1467,n41SharedConditionalS10A5L5R255J229T2Kind0Row1469,n41SharedConditionalS10A5L5R255J229T2Kind0Row1473,n41SharedConditionalS10A5L5R255J229T2Kind0Row1476,n41SharedConditionalS10A5L5R255J229T2Kind0Row1477,n41SharedConditionalS10A5L5R255J229T2Kind0Row1481,n41SharedConditionalS10A5L5R255J229T2Kind0Row1484,n41SharedConditionalS10A5L5R255J229T2Kind0Row1489,n41SharedConditionalS10A5L5R255J229T2Kind0Row1492,n41SharedConditionalS10A5L5R255J229T2Kind0Row1494,n41SharedConditionalS10A5L5R255J229T2Kind0Row1495]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1463, 1467, 1469, 1473, 1476, 1477, 1481, 1484, 1489, 1492, 1494, 1495] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1463_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1463 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1463_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1467_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1467 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1467_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1469_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1469 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1469_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1473_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1473 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1473_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1476_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1476 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1476_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1477_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1477 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1477_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1481_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1481 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1481_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1484_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1484 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1484_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1489_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1489 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1489_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1492_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1492 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1492_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1494_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1494 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1494_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1495_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1495 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1495_sub
end ProofLab.Erdos1011N41
