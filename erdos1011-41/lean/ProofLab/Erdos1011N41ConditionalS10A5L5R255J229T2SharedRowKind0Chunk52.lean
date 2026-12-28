import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1557 : Erdos1011Row := ⟨[(59, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1560 : Erdos1011Row := ⟨[(79, (1 : Int)), (836, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1565 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1568 : Erdos1011Row := ⟨[(59, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1570 : Erdos1011Row := ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1571 : Erdos1011Row := ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1573 : Erdos1011Row := ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1574 : Erdos1011Row := ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1575 : Erdos1011Row := ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1579 : Erdos1011Row := ⟨[(59, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1581 : Erdos1011Row := ⟨[(69, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1582 : Erdos1011Row := ⟨[(79, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1557,n41SharedConditionalS10A5L5R255J229T2Kind0Row1560,n41SharedConditionalS10A5L5R255J229T2Kind0Row1565,n41SharedConditionalS10A5L5R255J229T2Kind0Row1568,n41SharedConditionalS10A5L5R255J229T2Kind0Row1570,n41SharedConditionalS10A5L5R255J229T2Kind0Row1571,n41SharedConditionalS10A5L5R255J229T2Kind0Row1573,n41SharedConditionalS10A5L5R255J229T2Kind0Row1574,n41SharedConditionalS10A5L5R255J229T2Kind0Row1575,n41SharedConditionalS10A5L5R255J229T2Kind0Row1579,n41SharedConditionalS10A5L5R255J229T2Kind0Row1581,n41SharedConditionalS10A5L5R255J229T2Kind0Row1582]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1557, 1560, 1565, 1568, 1570, 1571, 1573, 1574, 1575, 1579, 1581, 1582] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1557_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1557 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1557_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1560_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1560 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1560_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1565_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1565 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1565_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1568_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1568 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1568_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1570_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1570 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1570_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1571_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1571 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1571_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1573_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1573 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1573_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1574_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1574 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1574_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1575_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1575 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1575_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1579_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1579 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1579_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1581_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1581 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1581_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1582_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1582 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1582_sub
end ProofLab.Erdos1011N41
