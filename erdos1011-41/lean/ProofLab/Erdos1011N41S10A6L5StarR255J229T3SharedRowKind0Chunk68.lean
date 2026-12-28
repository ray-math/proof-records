import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1870 : Erdos1011Row := ⟨[(9, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1871 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1874 : Erdos1011Row := ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1875 : Erdos1011Row := ⟨[(59, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1879 : Erdos1011Row := ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1882 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1885 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1886 : Erdos1011Row := ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1889 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1892 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1893 : Erdos1011Row := ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1896 : Erdos1011Row := ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk68 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1870,n41SharedS10A6L5StarR255J229T3Kind0Row1871,n41SharedS10A6L5StarR255J229T3Kind0Row1874,n41SharedS10A6L5StarR255J229T3Kind0Row1875,n41SharedS10A6L5StarR255J229T3Kind0Row1879,n41SharedS10A6L5StarR255J229T3Kind0Row1882,n41SharedS10A6L5StarR255J229T3Kind0Row1885,n41SharedS10A6L5StarR255J229T3Kind0Row1886,n41SharedS10A6L5StarR255J229T3Kind0Row1889,n41SharedS10A6L5StarR255J229T3Kind0Row1892,n41SharedS10A6L5StarR255J229T3Kind0Row1893,n41SharedS10A6L5StarR255J229T3Kind0Row1896]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk68_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk68 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1870, 1871, 1874, 1875, 1879, 1882, 1885, 1886, 1889, 1892, 1893, 1896] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk68, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk68_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1870_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1870 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1870_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1871_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1871 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1871_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1874_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1874 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1874_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1875_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1875 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1875_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1879_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1879 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1879_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1882_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1882 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1882_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1885_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1885 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1885_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1886_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1886 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1886_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1889_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1889 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1889_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1892_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1892 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1892_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1893_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1893 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1893_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1896_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1896 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk68_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1896_sub
end ProofLab.Erdos1011N41
