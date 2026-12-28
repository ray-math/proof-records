import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1459 : Erdos1011Row := ⟨[(79, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1462 : Erdos1011Row := ⟨[(69, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1463 : Erdos1011Row := ⟨[(79, (1 : Int)), (804, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1467 : Erdos1011Row := ⟨[(9, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1469 : Erdos1011Row := ⟨[(69, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1470 : Erdos1011Row := ⟨[(79, (1 : Int)), (805, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1472 : Erdos1011Row := ⟨[(16, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1473 : Erdos1011Row := ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1476 : Erdos1011Row := ⟨[(69, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1477 : Erdos1011Row := ⟨[(79, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1481 : Erdos1011Row := ⟨[(29, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1483 : Erdos1011Row := ⟨[(69, (1 : Int)), (808, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1459,n41SharedConditionalS10A5L5R509J229T2Kind0Row1462,n41SharedConditionalS10A5L5R509J229T2Kind0Row1463,n41SharedConditionalS10A5L5R509J229T2Kind0Row1467,n41SharedConditionalS10A5L5R509J229T2Kind0Row1469,n41SharedConditionalS10A5L5R509J229T2Kind0Row1470,n41SharedConditionalS10A5L5R509J229T2Kind0Row1472,n41SharedConditionalS10A5L5R509J229T2Kind0Row1473,n41SharedConditionalS10A5L5R509J229T2Kind0Row1476,n41SharedConditionalS10A5L5R509J229T2Kind0Row1477,n41SharedConditionalS10A5L5R509J229T2Kind0Row1481,n41SharedConditionalS10A5L5R509J229T2Kind0Row1483]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1459, 1462, 1463, 1467, 1469, 1470, 1472, 1473, 1476, 1477, 1481, 1483] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1459_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1459 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1459_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1462_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1462 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1462_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1463_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1463 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1463_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1467_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1467 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1467_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1469_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1469 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1469_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1470_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1470 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1470_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1472_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1472 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1472_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1473_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1473 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1473_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1476_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1476 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1476_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1477_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1477 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1477_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1481_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1481 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1481_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1483_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1483 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1483_sub
end ProofLab.Erdos1011N41
