import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1596 : Erdos1011Row := ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1597 : Erdos1011Row := ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1598 : Erdos1011Row := ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1604 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1605 : Erdos1011Row := ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1607 : Erdos1011Row := ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1608 : Erdos1011Row := ⟨[(47, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1609 : Erdos1011Row := ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1618 : Erdos1011Row := ⟨[(46, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1619 : Erdos1011Row := ⟨[(47, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1620 : Erdos1011Row := ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1635 : Erdos1011Row := ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1596,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1597,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1598,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1604,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1605,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1607,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1608,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1609,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1618,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1619,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1620,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1635]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1596, 1597, 1598, 1604, 1605, 1607, 1608, 1609, 1618, 1619, 1620, 1635] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1596_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1596 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1596_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1597_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1597 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1597_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1598_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1598 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1598_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1604_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1604 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1604_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1605_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1605 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1605_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1607_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1607 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1607_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1608_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1608 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1608_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1609_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1609 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1609_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1618_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1618 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1618_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1619_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1619 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1619_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1620_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1620 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1620_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1635_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1635 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1635_sub
end ProofLab.Erdos1011N41
