import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1916 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1919 : Erdos1011Row := ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1921 : Erdos1011Row := ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1928 : Erdos1011Row := ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1929 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1930 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1935 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1936 : Erdos1011Row := ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1937 : Erdos1011Row := ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1938 : Erdos1011Row := ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1939 : Erdos1011Row := ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1940 : Erdos1011Row := ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk54 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1916,n41SharedS10A5L5R127J101T5Kind0Row1919,n41SharedS10A5L5R127J101T5Kind0Row1921,n41SharedS10A5L5R127J101T5Kind0Row1928,n41SharedS10A5L5R127J101T5Kind0Row1929,n41SharedS10A5L5R127J101T5Kind0Row1930,n41SharedS10A5L5R127J101T5Kind0Row1935,n41SharedS10A5L5R127J101T5Kind0Row1936,n41SharedS10A5L5R127J101T5Kind0Row1937,n41SharedS10A5L5R127J101T5Kind0Row1938,n41SharedS10A5L5R127J101T5Kind0Row1939,n41SharedS10A5L5R127J101T5Kind0Row1940]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk54_eq : n41SharedS10A5L5R127J101T5Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1916, 1919, 1921, 1928, 1929, 1930, 1935, 1936, 1937, 1938, 1939, 1940] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk54_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk54, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk54_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1916_sub : n41SharedS10A5L5R127J101T5Kind0Row1916 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1916_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1919_sub : n41SharedS10A5L5R127J101T5Kind0Row1919 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1919_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1921_sub : n41SharedS10A5L5R127J101T5Kind0Row1921 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1921_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1928_sub : n41SharedS10A5L5R127J101T5Kind0Row1928 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1928_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1929_sub : n41SharedS10A5L5R127J101T5Kind0Row1929 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1929_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1930_sub : n41SharedS10A5L5R127J101T5Kind0Row1930 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1930_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1935_sub : n41SharedS10A5L5R127J101T5Kind0Row1935 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1935_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1936_sub : n41SharedS10A5L5R127J101T5Kind0Row1936 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1936_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1937_sub : n41SharedS10A5L5R127J101T5Kind0Row1937 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1937_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1938_sub : n41SharedS10A5L5R127J101T5Kind0Row1938 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1938_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1939_sub : n41SharedS10A5L5R127J101T5Kind0Row1939 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1939_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1940_sub : n41SharedS10A5L5R127J101T5Kind0Row1940 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1940_sub
end ProofLab.Erdos1011N41
