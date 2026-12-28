import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1914 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1916 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1923 : Erdos1011Row := ⟨[(996, (1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1924 : Erdos1011Row := ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1925 : Erdos1011Row := ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1926 : Erdos1011Row := ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1928 : Erdos1011Row := ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1929 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1930 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1935 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1936 : Erdos1011Row := ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1937 : Erdos1011Row := ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk54 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1914,n41SharedS10A5L5R253J101T4Kind0Row1916,n41SharedS10A5L5R253J101T4Kind0Row1923,n41SharedS10A5L5R253J101T4Kind0Row1924,n41SharedS10A5L5R253J101T4Kind0Row1925,n41SharedS10A5L5R253J101T4Kind0Row1926,n41SharedS10A5L5R253J101T4Kind0Row1928,n41SharedS10A5L5R253J101T4Kind0Row1929,n41SharedS10A5L5R253J101T4Kind0Row1930,n41SharedS10A5L5R253J101T4Kind0Row1935,n41SharedS10A5L5R253J101T4Kind0Row1936,n41SharedS10A5L5R253J101T4Kind0Row1937]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk54_eq : n41SharedS10A5L5R253J101T4Kind0Chunk54 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1914, 1916, 1923, 1924, 1925, 1926, 1928, 1929, 1930, 1935, 1936, 1937] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk54_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk54, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk54_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1914_sub : n41SharedS10A5L5R253J101T4Kind0Row1914 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1914_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1916_sub : n41SharedS10A5L5R253J101T4Kind0Row1916 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1916_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1923_sub : n41SharedS10A5L5R253J101T4Kind0Row1923 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1923_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1924_sub : n41SharedS10A5L5R253J101T4Kind0Row1924 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1924_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1925_sub : n41SharedS10A5L5R253J101T4Kind0Row1925 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1925_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1926_sub : n41SharedS10A5L5R253J101T4Kind0Row1926 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1926_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1928_sub : n41SharedS10A5L5R253J101T4Kind0Row1928 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1928_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1929_sub : n41SharedS10A5L5R253J101T4Kind0Row1929 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1929_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1930_sub : n41SharedS10A5L5R253J101T4Kind0Row1930 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1930_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1935_sub : n41SharedS10A5L5R253J101T4Kind0Row1935 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1935_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1936_sub : n41SharedS10A5L5R253J101T4Kind0Row1936 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1936_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1937_sub : n41SharedS10A5L5R253J101T4Kind0Row1937 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk54_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1937_sub
end ProofLab.Erdos1011N41
