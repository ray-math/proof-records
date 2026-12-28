import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row1676 : Erdos1011Row := ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1677 : Erdos1011Row := ⟨[(67, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1678 : Erdos1011Row := ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1679 : Erdos1011Row := ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1851 : Erdos1011Row := ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1852 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1855 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1929 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1930 : Erdos1011Row := ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1931 : Erdos1011Row := ⟨[(19, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1932 : Erdos1011Row := ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row1933 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk12 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row1676,n41SharedS10A6L5StarR63J37T2Kind0Row1677,n41SharedS10A6L5StarR63J37T2Kind0Row1678,n41SharedS10A6L5StarR63J37T2Kind0Row1679,n41SharedS10A6L5StarR63J37T2Kind0Row1851,n41SharedS10A6L5StarR63J37T2Kind0Row1852,n41SharedS10A6L5StarR63J37T2Kind0Row1855,n41SharedS10A6L5StarR63J37T2Kind0Row1929,n41SharedS10A6L5StarR63J37T2Kind0Row1930,n41SharedS10A6L5StarR63J37T2Kind0Row1931,n41SharedS10A6L5StarR63J37T2Kind0Row1932,n41SharedS10A6L5StarR63J37T2Kind0Row1933]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk12_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [1676, 1677, 1678, 1679, 1851, 1852, 1855, 1929, 1930, 1931, 1932, 1933] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk12, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1676_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1676 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1676_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1677_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1677 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1677_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1678_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1678 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1678_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1679_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1679 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1679_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1851_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1851 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1851_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1852_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1852 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1852_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1855_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1855 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1855_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1929_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1929 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1929_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1930_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1930 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1930_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1931_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1931 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1931_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1932_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1932 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1932_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row1933_sub : n41SharedS10A6L5StarR63J37T2Kind0Row1933 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row1933_sub
end ProofLab.Erdos1011N41
