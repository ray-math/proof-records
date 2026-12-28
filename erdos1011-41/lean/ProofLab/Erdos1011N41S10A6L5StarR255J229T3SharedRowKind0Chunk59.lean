import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1683 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1687 : Erdos1011Row := ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1689 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1690 : Erdos1011Row := ⟨[(79, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1692 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1696 : Erdos1011Row := ⟨[(9, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1697 : Erdos1011Row := ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1698 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1699 : Erdos1011Row := ⟨[(37, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1703 : Erdos1011Row := ⟨[(59, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1705 : Erdos1011Row := ⟨[(69, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1709 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk59 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1683,n41SharedS10A6L5StarR255J229T3Kind0Row1687,n41SharedS10A6L5StarR255J229T3Kind0Row1689,n41SharedS10A6L5StarR255J229T3Kind0Row1690,n41SharedS10A6L5StarR255J229T3Kind0Row1692,n41SharedS10A6L5StarR255J229T3Kind0Row1696,n41SharedS10A6L5StarR255J229T3Kind0Row1697,n41SharedS10A6L5StarR255J229T3Kind0Row1698,n41SharedS10A6L5StarR255J229T3Kind0Row1699,n41SharedS10A6L5StarR255J229T3Kind0Row1703,n41SharedS10A6L5StarR255J229T3Kind0Row1705,n41SharedS10A6L5StarR255J229T3Kind0Row1709]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk59_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1683, 1687, 1689, 1690, 1692, 1696, 1697, 1698, 1699, 1703, 1705, 1709] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk59, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk59_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1683_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1683 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1683_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1687_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1687 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1687_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1689_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1689 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1689_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1690_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1690 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1690_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1692_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1692 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1692_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1696_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1696 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1696_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1697_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1697 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1697_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1698_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1698 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1698_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1699_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1699 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1699_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1703_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1703 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1703_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1705_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1705 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1705_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1709_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1709 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1709_sub
end ProofLab.Erdos1011N41
