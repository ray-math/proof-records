import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1681 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1682 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1683 : Erdos1011Row := ⟨[(37, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1692 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1697 : Erdos1011Row := ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1698 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1699 : Erdos1011Row := ⟨[(37, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1709 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1710 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1713 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk40 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1678,n41SharedS10A6L5StarR511J229T2Kind0Row1679,n41SharedS10A6L5StarR511J229T2Kind0Row1681,n41SharedS10A6L5StarR511J229T2Kind0Row1682,n41SharedS10A6L5StarR511J229T2Kind0Row1683,n41SharedS10A6L5StarR511J229T2Kind0Row1692,n41SharedS10A6L5StarR511J229T2Kind0Row1697,n41SharedS10A6L5StarR511J229T2Kind0Row1698,n41SharedS10A6L5StarR511J229T2Kind0Row1699,n41SharedS10A6L5StarR511J229T2Kind0Row1709,n41SharedS10A6L5StarR511J229T2Kind0Row1710,n41SharedS10A6L5StarR511J229T2Kind0Row1713]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk40_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1678, 1679, 1681, 1682, 1683, 1692, 1697, 1698, 1699, 1709, 1710, 1713] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk40, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk40_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1678_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1678 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1678_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1679_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1679 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1679_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1681_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1681 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1681_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1682_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1682 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1682_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1683_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1683 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1683_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1692_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1692 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1692_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1697_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1697 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1697_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1698_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1698 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1698_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1699_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1699 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1699_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1709_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1709 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1709_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1710_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1710 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1710_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1713_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1713 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1713_sub
end ProofLab.Erdos1011N41
