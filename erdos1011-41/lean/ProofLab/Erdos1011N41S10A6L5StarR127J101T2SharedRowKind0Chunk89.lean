import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1897 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1900 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1901 : Erdos1011Row := ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1902 : Erdos1011Row := ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1903 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1904 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1909 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1910 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1911 : Erdos1011Row := ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1912 : Erdos1011Row := ⟨[(48, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1913 : Erdos1011Row := ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1915 : Erdos1011Row := ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk89 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1897,n41SharedS10A6L5StarR127J101T2Kind0Row1900,n41SharedS10A6L5StarR127J101T2Kind0Row1901,n41SharedS10A6L5StarR127J101T2Kind0Row1902,n41SharedS10A6L5StarR127J101T2Kind0Row1903,n41SharedS10A6L5StarR127J101T2Kind0Row1904,n41SharedS10A6L5StarR127J101T2Kind0Row1909,n41SharedS10A6L5StarR127J101T2Kind0Row1910,n41SharedS10A6L5StarR127J101T2Kind0Row1911,n41SharedS10A6L5StarR127J101T2Kind0Row1912,n41SharedS10A6L5StarR127J101T2Kind0Row1913,n41SharedS10A6L5StarR127J101T2Kind0Row1915]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk89_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk89 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1897, 1900, 1901, 1902, 1903, 1904, 1909, 1910, 1911, 1912, 1913, 1915] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk89, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk89_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1897_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1897 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1897_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1900_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1900 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1900_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1901_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1901 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1901_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1902_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1902 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1902_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1903_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1903 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1903_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1904_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1904 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1904_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1909_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1909 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1909_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1910_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1910 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1910_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1911_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1911 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1911_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1912_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1912 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1912_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1913_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1913 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1913_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1915_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1915 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk89_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1915_sub
end ProofLab.Erdos1011N41
