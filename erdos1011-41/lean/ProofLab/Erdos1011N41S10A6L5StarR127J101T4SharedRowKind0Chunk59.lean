import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1919 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1920 : Erdos1011Row := ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1923 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1924 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1926 : Erdos1011Row := ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1929 : Erdos1011Row := ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1933 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1938 : Erdos1011Row := ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1940 : Erdos1011Row := ⟨[(69, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1945 : Erdos1011Row := ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1946 : Erdos1011Row := ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1948 : Erdos1011Row := ⟨[(28, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk59 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1919,n41SharedS10A6L5StarR127J101T4Kind0Row1920,n41SharedS10A6L5StarR127J101T4Kind0Row1923,n41SharedS10A6L5StarR127J101T4Kind0Row1924,n41SharedS10A6L5StarR127J101T4Kind0Row1926,n41SharedS10A6L5StarR127J101T4Kind0Row1929,n41SharedS10A6L5StarR127J101T4Kind0Row1933,n41SharedS10A6L5StarR127J101T4Kind0Row1938,n41SharedS10A6L5StarR127J101T4Kind0Row1940,n41SharedS10A6L5StarR127J101T4Kind0Row1945,n41SharedS10A6L5StarR127J101T4Kind0Row1946,n41SharedS10A6L5StarR127J101T4Kind0Row1948]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk59_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk59 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1919, 1920, 1923, 1924, 1926, 1929, 1933, 1938, 1940, 1945, 1946, 1948] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk59, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk59_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1919_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1919 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1919_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1920_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1920 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1920_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1923_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1923 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1923_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1924_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1924 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1924_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1926_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1926 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1926_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1929_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1929 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1929_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1933_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1933 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1933_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1938_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1938 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1938_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1940_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1940 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1940_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1945_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1945 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1945_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1946_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1946 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1946_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1948_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1948 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk59_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1948_sub
end ProofLab.Erdos1011N41
