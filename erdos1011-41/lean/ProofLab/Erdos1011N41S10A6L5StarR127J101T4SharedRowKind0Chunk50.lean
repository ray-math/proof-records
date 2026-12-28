import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1677 : Erdos1011Row := ⟨[(67, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1681 : Erdos1011Row := ⟨[(35, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1682 : Erdos1011Row := ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1687 : Erdos1011Row := ⟨[(59, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1689 : Erdos1011Row := ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1692 : Erdos1011Row := ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1696 : Erdos1011Row := ⟨[(9, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1697 : Erdos1011Row := ⟨[(35, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1698 : Erdos1011Row := ⟨[(36, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1703 : Erdos1011Row := ⟨[(59, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk50 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1677,n41SharedS10A6L5StarR127J101T4Kind0Row1678,n41SharedS10A6L5StarR127J101T4Kind0Row1679,n41SharedS10A6L5StarR127J101T4Kind0Row1681,n41SharedS10A6L5StarR127J101T4Kind0Row1682,n41SharedS10A6L5StarR127J101T4Kind0Row1687,n41SharedS10A6L5StarR127J101T4Kind0Row1689,n41SharedS10A6L5StarR127J101T4Kind0Row1692,n41SharedS10A6L5StarR127J101T4Kind0Row1696,n41SharedS10A6L5StarR127J101T4Kind0Row1697,n41SharedS10A6L5StarR127J101T4Kind0Row1698,n41SharedS10A6L5StarR127J101T4Kind0Row1703]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk50_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1677, 1678, 1679, 1681, 1682, 1687, 1689, 1692, 1696, 1697, 1698, 1703] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk50, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk50_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1677_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1677 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1677_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1678_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1678 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1678_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1679_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1679 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1679_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1681_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1681 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1681_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1682_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1682 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1682_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1687_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1687 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1687_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1689_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1689 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1689_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1692_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1692 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1692_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1696_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1696 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1696_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1697_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1697 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1697_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1698_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1698 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1698_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1703_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1703 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1703_sub
end ProofLab.Erdos1011N41
