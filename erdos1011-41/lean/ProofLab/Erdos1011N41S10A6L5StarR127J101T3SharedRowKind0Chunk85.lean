import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1909 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1910 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1911 : Erdos1011Row := ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1913 : Erdos1011Row := ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1914 : Erdos1011Row := ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1915 : Erdos1011Row := ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1917 : Erdos1011Row := ⟨[(932, (1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1918 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1919 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1923 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1924 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1926 : Erdos1011Row := ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk85 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1909,n41SharedS10A6L5StarR127J101T3Kind0Row1910,n41SharedS10A6L5StarR127J101T3Kind0Row1911,n41SharedS10A6L5StarR127J101T3Kind0Row1913,n41SharedS10A6L5StarR127J101T3Kind0Row1914,n41SharedS10A6L5StarR127J101T3Kind0Row1915,n41SharedS10A6L5StarR127J101T3Kind0Row1917,n41SharedS10A6L5StarR127J101T3Kind0Row1918,n41SharedS10A6L5StarR127J101T3Kind0Row1919,n41SharedS10A6L5StarR127J101T3Kind0Row1923,n41SharedS10A6L5StarR127J101T3Kind0Row1924,n41SharedS10A6L5StarR127J101T3Kind0Row1926]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk85_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk85 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1909, 1910, 1911, 1913, 1914, 1915, 1917, 1918, 1919, 1923, 1924, 1926] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk85, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk85_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1909_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1909 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1909_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1910_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1910 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1910_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1911_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1911 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1911_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1913_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1913 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1913_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1914_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1914 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1914_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1915_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1915 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1915_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1917_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1917 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1917_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1918_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1918 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1918_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1919_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1919 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1919_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1923_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1923 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1923_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1924_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1924 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1924_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1926_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1926 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk85_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1926_sub
end ProofLab.Erdos1011N41
