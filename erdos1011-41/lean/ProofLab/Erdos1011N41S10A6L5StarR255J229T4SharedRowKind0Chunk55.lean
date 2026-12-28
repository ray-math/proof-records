import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1825 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1829 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1830 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1835 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1844 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1846 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1851 : Erdos1011Row := ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1852 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1854 : Erdos1011Row := ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1855 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1856 : Erdos1011Row := ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1857 : Erdos1011Row := ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk55 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1825,n41SharedS10A6L5StarR255J229T4Kind0Row1829,n41SharedS10A6L5StarR255J229T4Kind0Row1830,n41SharedS10A6L5StarR255J229T4Kind0Row1835,n41SharedS10A6L5StarR255J229T4Kind0Row1844,n41SharedS10A6L5StarR255J229T4Kind0Row1846,n41SharedS10A6L5StarR255J229T4Kind0Row1851,n41SharedS10A6L5StarR255J229T4Kind0Row1852,n41SharedS10A6L5StarR255J229T4Kind0Row1854,n41SharedS10A6L5StarR255J229T4Kind0Row1855,n41SharedS10A6L5StarR255J229T4Kind0Row1856,n41SharedS10A6L5StarR255J229T4Kind0Row1857]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk55_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1825, 1829, 1830, 1835, 1844, 1846, 1851, 1852, 1854, 1855, 1856, 1857] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk55, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk55_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1825_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1825 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1825_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1829_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1829 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1829_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1830_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1830 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1830_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1835_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1835 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1835_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1844_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1844 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1844_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1846_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1846 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1846_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1851_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1851 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1851_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1852_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1852 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1852_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1854_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1854 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1854_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1855_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1855 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1855_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1856_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1856 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1856_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1857_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1857 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1857_sub
end ProofLab.Erdos1011N41
