import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1861 : Erdos1011Row := ⟨[(35, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1869 : Erdos1011Row := ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1886 : Erdos1011Row := ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1887 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1913 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1935 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1936 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1938 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1951 : Erdos1011Row := ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1953 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1955 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1963 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row1861,n41SharedS10A7L5EdgeR127J101T3Kind0Row1869,n41SharedS10A7L5EdgeR127J101T3Kind0Row1886,n41SharedS10A7L5EdgeR127J101T3Kind0Row1887,n41SharedS10A7L5EdgeR127J101T3Kind0Row1913,n41SharedS10A7L5EdgeR127J101T3Kind0Row1935,n41SharedS10A7L5EdgeR127J101T3Kind0Row1936,n41SharedS10A7L5EdgeR127J101T3Kind0Row1938,n41SharedS10A7L5EdgeR127J101T3Kind0Row1951,n41SharedS10A7L5EdgeR127J101T3Kind0Row1953,n41SharedS10A7L5EdgeR127J101T3Kind0Row1955,n41SharedS10A7L5EdgeR127J101T3Kind0Row1963]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [1861, 1869, 1886, 1887, 1913, 1935, 1936, 1938, 1951, 1953, 1955, 1963] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1861_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1861 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1861_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1869_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1869 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1869_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1886_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1886 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1886_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1887_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1887 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1887_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1913_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1913 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1913_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1935_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1935 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1935_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1936_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1936 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1936_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1938_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1938 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1938_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1951_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1951 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1951_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1953_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1953 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1953_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1955_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1955 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1955_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1963_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1963 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1963_sub
end ProofLab.Erdos1011N41
