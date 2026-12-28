import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1929 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1932 : Erdos1011Row := ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1933 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1937 : Erdos1011Row := ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1938 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1940 : Erdos1011Row := ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1946 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1948 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1949 : Erdos1011Row := ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1950 : Erdos1011Row := ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1951 : Erdos1011Row := ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk86 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1929,n41SharedS10A6L5StarR127J101T3Kind0Row1932,n41SharedS10A6L5StarR127J101T3Kind0Row1933,n41SharedS10A6L5StarR127J101T3Kind0Row1937,n41SharedS10A6L5StarR127J101T3Kind0Row1938,n41SharedS10A6L5StarR127J101T3Kind0Row1940,n41SharedS10A6L5StarR127J101T3Kind0Row1945,n41SharedS10A6L5StarR127J101T3Kind0Row1946,n41SharedS10A6L5StarR127J101T3Kind0Row1948,n41SharedS10A6L5StarR127J101T3Kind0Row1949,n41SharedS10A6L5StarR127J101T3Kind0Row1950,n41SharedS10A6L5StarR127J101T3Kind0Row1951]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk86_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk86 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1929, 1932, 1933, 1937, 1938, 1940, 1945, 1946, 1948, 1949, 1950, 1951] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk86, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk86_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1929_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1929 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1929_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1932_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1932 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1932_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1933_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1933 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1933_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1937_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1937 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1937_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1938_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1938 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1938_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1940_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1940 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1940_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1945_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1945 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1945_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1946_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1946 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1946_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1948_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1948 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1948_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1949_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1949 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1949_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1950_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1950 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1950_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1951_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1951 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk86_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1951_sub
end ProofLab.Erdos1011N41
