import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1591 : Erdos1011Row := ⟨[(39, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1593 : Erdos1011Row := ⟨[(69, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1594 : Erdos1011Row := ⟨[(79, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1596 : Erdos1011Row := ⟨[(46, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1597 : Erdos1011Row := ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1598 : Erdos1011Row := ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1600 : Erdos1011Row := ⟨[(69, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1601 : Erdos1011Row := ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1603 : Erdos1011Row := ⟨[(14, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1604 : Erdos1011Row := ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1605 : Erdos1011Row := ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1607 : Erdos1011Row := ⟨[(46, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1591,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1593,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1594,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1596,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1597,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1598,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1600,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1601,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1603,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1604,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1605,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1607]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1591, 1593, 1594, 1596, 1597, 1598, 1600, 1601, 1603, 1604, 1605, 1607] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1591_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1591 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1591_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1593_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1593 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1593_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1594_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1594 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1594_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1596_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1596 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1596_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1597_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1597 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1597_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1598_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1598 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1598_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1600_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1600 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1600_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1601_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1601 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1601_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1603_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1603 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1603_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1604_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1604 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1604_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1605_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1605 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1605_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1607_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1607 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1607_sub
end ProofLab.Erdos1011N41
