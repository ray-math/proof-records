import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row1882 : Erdos1011Row := ⟨[(35, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1885 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1889 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1890 : Erdos1011Row := ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1892 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1897 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1900 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1901 : Erdos1011Row := ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1903 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1909 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1911 : Erdos1011Row := ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1914 : Erdos1011Row := ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk51 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row1882,n41SharedS10A6L5StarR509J229T3Kind0Row1885,n41SharedS10A6L5StarR509J229T3Kind0Row1889,n41SharedS10A6L5StarR509J229T3Kind0Row1890,n41SharedS10A6L5StarR509J229T3Kind0Row1892,n41SharedS10A6L5StarR509J229T3Kind0Row1897,n41SharedS10A6L5StarR509J229T3Kind0Row1900,n41SharedS10A6L5StarR509J229T3Kind0Row1901,n41SharedS10A6L5StarR509J229T3Kind0Row1903,n41SharedS10A6L5StarR509J229T3Kind0Row1909,n41SharedS10A6L5StarR509J229T3Kind0Row1911,n41SharedS10A6L5StarR509J229T3Kind0Row1914]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk51_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk51 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [1882, 1885, 1889, 1890, 1892, 1897, 1900, 1901, 1903, 1909, 1911, 1914] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk51, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk51_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1882_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1882 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1882_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1885_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1885 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1885_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1889_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1889 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1889_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1890_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1890 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1890_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1892_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1892 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1892_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1897_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1897 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1897_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1900_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1900 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1900_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1901_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1901 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1901_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1903_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1903 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1903_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1909_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1909 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1909_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1911_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1911 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1911_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1914_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1914 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1914_sub
end ProofLab.Erdos1011N41
