import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1681 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1682 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1683 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1684 : Erdos1011Row := ⟨[(39, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1687 : Erdos1011Row := ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1689 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1690 : Erdos1011Row := ⟨[(79, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1692 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1696 : Erdos1011Row := ⟨[(9, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1697 : Erdos1011Row := ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1698 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1679,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1681,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1682,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1683,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1684,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1687,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1689,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1690,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1692,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1696,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1697,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1698]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1679, 1681, 1682, 1683, 1684, 1687, 1689, 1690, 1692, 1696, 1697, 1698] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1679_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1679 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1679_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1681_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1681 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1681_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1682_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1682 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1682_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1683_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1683 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1683_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1684_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1684 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1684_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1687_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1687 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1687_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1689_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1689 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1689_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1690_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1690 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1690_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1692_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1692 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1692_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1696_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1696 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1696_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1697_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1697 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1697_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1698_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1698 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk62_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1698_sub
end ProofLab.Erdos1011N41
