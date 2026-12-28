import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1667 : Erdos1011Row := ⟨[(6, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1668 : Erdos1011Row := ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1669 : Erdos1011Row := ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1670 : Erdos1011Row := ⟨[(25, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1671 : Erdos1011Row := ⟨[(26, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1672 : Erdos1011Row := ⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1673 : Erdos1011Row := ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1675 : Erdos1011Row := ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1676 : Erdos1011Row := ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1677 : Erdos1011Row := ⟨[(67, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1667,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1668,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1669,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1670,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1671,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1672,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1673,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1675,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1676,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1677,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1678,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1679]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1667, 1668, 1669, 1670, 1671, 1672, 1673, 1675, 1676, 1677, 1678, 1679] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1667_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1667 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1667_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1668_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1668 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1668_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1669_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1669 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1669_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1670_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1670 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1670_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1671_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1671 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1671_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1672_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1672 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1672_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1673_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1673 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1673_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1675_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1675 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1675_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1676_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1676 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1676_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1677_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1677 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1677_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1678_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1678 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1678_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1679_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1679 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1679_sub
end ProofLab.Erdos1011N41
