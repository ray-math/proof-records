import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1921 : Erdos1011Row := ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1923 : Erdos1011Row := ⟨[(996, (1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1924 : Erdos1011Row := ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1925 : Erdos1011Row := ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1926 : Erdos1011Row := ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1928 : Erdos1011Row := ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1929 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1930 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1934 : Erdos1011Row := ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1935 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1936 : Erdos1011Row := ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1937 : Erdos1011Row := ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk82 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1921,n41SharedS10A5L5R127J101T2Kind0Row1923,n41SharedS10A5L5R127J101T2Kind0Row1924,n41SharedS10A5L5R127J101T2Kind0Row1925,n41SharedS10A5L5R127J101T2Kind0Row1926,n41SharedS10A5L5R127J101T2Kind0Row1928,n41SharedS10A5L5R127J101T2Kind0Row1929,n41SharedS10A5L5R127J101T2Kind0Row1930,n41SharedS10A5L5R127J101T2Kind0Row1934,n41SharedS10A5L5R127J101T2Kind0Row1935,n41SharedS10A5L5R127J101T2Kind0Row1936,n41SharedS10A5L5R127J101T2Kind0Row1937]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk82_eq : n41SharedS10A5L5R127J101T2Kind0Chunk82 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1921, 1923, 1924, 1925, 1926, 1928, 1929, 1930, 1934, 1935, 1936, 1937] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk82_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk82, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk82_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1921_sub : n41SharedS10A5L5R127J101T2Kind0Row1921 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1921_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1923_sub : n41SharedS10A5L5R127J101T2Kind0Row1923 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1923_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1924_sub : n41SharedS10A5L5R127J101T2Kind0Row1924 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1924_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1925_sub : n41SharedS10A5L5R127J101T2Kind0Row1925 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1925_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1926_sub : n41SharedS10A5L5R127J101T2Kind0Row1926 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1926_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1928_sub : n41SharedS10A5L5R127J101T2Kind0Row1928 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1928_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1929_sub : n41SharedS10A5L5R127J101T2Kind0Row1929 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1929_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1930_sub : n41SharedS10A5L5R127J101T2Kind0Row1930 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1930_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1934_sub : n41SharedS10A5L5R127J101T2Kind0Row1934 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1934_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1935_sub : n41SharedS10A5L5R127J101T2Kind0Row1935 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1935_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1936_sub : n41SharedS10A5L5R127J101T2Kind0Row1936 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1936_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1937_sub : n41SharedS10A5L5R127J101T2Kind0Row1937 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1937_sub
end ProofLab.Erdos1011N41
