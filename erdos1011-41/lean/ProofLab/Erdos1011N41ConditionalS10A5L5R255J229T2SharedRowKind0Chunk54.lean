import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1614 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1615 : Erdos1011Row := ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1618 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1619 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1620 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1621 : Erdos1011Row := ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1623 : Erdos1011Row := ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1624 : Erdos1011Row := ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1625 : Erdos1011Row := ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1627 : Erdos1011Row := ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1628 : Erdos1011Row := ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1629 : Erdos1011Row := ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1614,n41SharedConditionalS10A5L5R255J229T2Kind0Row1615,n41SharedConditionalS10A5L5R255J229T2Kind0Row1618,n41SharedConditionalS10A5L5R255J229T2Kind0Row1619,n41SharedConditionalS10A5L5R255J229T2Kind0Row1620,n41SharedConditionalS10A5L5R255J229T2Kind0Row1621,n41SharedConditionalS10A5L5R255J229T2Kind0Row1623,n41SharedConditionalS10A5L5R255J229T2Kind0Row1624,n41SharedConditionalS10A5L5R255J229T2Kind0Row1625,n41SharedConditionalS10A5L5R255J229T2Kind0Row1627,n41SharedConditionalS10A5L5R255J229T2Kind0Row1628,n41SharedConditionalS10A5L5R255J229T2Kind0Row1629]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1614, 1615, 1618, 1619, 1620, 1621, 1623, 1624, 1625, 1627, 1628, 1629] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1614_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1614 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1614_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1615_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1615 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1615_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1618_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1618 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1618_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1619_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1619 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1619_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1620_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1620 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1620_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1621_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1621 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1621_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1623_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1623 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1623_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1624_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1624 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1624_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1625_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1625 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1625_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1627_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1627 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1627_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1628_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1628 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1628_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1629_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1629 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1629_sub
end ProofLab.Erdos1011N41
