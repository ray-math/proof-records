import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1587 : Erdos1011Row := ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1590 : Erdos1011Row := ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1592 : Erdos1011Row := ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1593 : Erdos1011Row := ⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1595 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1596 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1597 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1601 : Erdos1011Row := ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1603 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1604 : Erdos1011Row := ⟨[(79, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1606 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1612 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1587,n41SharedConditionalS10A5L5R255J229T2Kind0Row1590,n41SharedConditionalS10A5L5R255J229T2Kind0Row1592,n41SharedConditionalS10A5L5R255J229T2Kind0Row1593,n41SharedConditionalS10A5L5R255J229T2Kind0Row1595,n41SharedConditionalS10A5L5R255J229T2Kind0Row1596,n41SharedConditionalS10A5L5R255J229T2Kind0Row1597,n41SharedConditionalS10A5L5R255J229T2Kind0Row1601,n41SharedConditionalS10A5L5R255J229T2Kind0Row1603,n41SharedConditionalS10A5L5R255J229T2Kind0Row1604,n41SharedConditionalS10A5L5R255J229T2Kind0Row1606,n41SharedConditionalS10A5L5R255J229T2Kind0Row1612]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1587, 1590, 1592, 1593, 1595, 1596, 1597, 1601, 1603, 1604, 1606, 1612] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1587_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1587 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1587_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1590_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1590 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1590_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1592_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1592 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1592_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1593_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1593 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1593_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1595_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1595 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1595_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1596_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1596 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1596_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1597_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1597 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1597_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1601_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1601 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1601_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1603_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1603 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1603_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1604_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1604 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1604_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1606_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1606 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1606_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1612_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1612 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1612_sub
end ProofLab.Erdos1011N41
