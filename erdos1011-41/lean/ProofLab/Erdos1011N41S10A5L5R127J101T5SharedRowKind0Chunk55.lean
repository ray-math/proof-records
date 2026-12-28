import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1942 : Erdos1011Row := ⟨[(27, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1943 : Erdos1011Row := ⟨[(28, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1944 : Erdos1011Row := ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1950 : Erdos1011Row := ⟨[(7, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1951 : Erdos1011Row := ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1952 : Erdos1011Row := ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1953 : Erdos1011Row := ⟨[(27, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1954 : Erdos1011Row := ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1955 : Erdos1011Row := ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1959 : Erdos1011Row := ⟨[(1004, (1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1960 : Erdos1011Row := ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1961 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk55 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1942,n41SharedS10A5L5R127J101T5Kind0Row1943,n41SharedS10A5L5R127J101T5Kind0Row1944,n41SharedS10A5L5R127J101T5Kind0Row1950,n41SharedS10A5L5R127J101T5Kind0Row1951,n41SharedS10A5L5R127J101T5Kind0Row1952,n41SharedS10A5L5R127J101T5Kind0Row1953,n41SharedS10A5L5R127J101T5Kind0Row1954,n41SharedS10A5L5R127J101T5Kind0Row1955,n41SharedS10A5L5R127J101T5Kind0Row1959,n41SharedS10A5L5R127J101T5Kind0Row1960,n41SharedS10A5L5R127J101T5Kind0Row1961]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk55_eq : n41SharedS10A5L5R127J101T5Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1942, 1943, 1944, 1950, 1951, 1952, 1953, 1954, 1955, 1959, 1960, 1961] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk55_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk55, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk55_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1942_sub : n41SharedS10A5L5R127J101T5Kind0Row1942 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1942_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1943_sub : n41SharedS10A5L5R127J101T5Kind0Row1943 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1943_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1944_sub : n41SharedS10A5L5R127J101T5Kind0Row1944 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1944_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1950_sub : n41SharedS10A5L5R127J101T5Kind0Row1950 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1950_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1951_sub : n41SharedS10A5L5R127J101T5Kind0Row1951 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1951_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1952_sub : n41SharedS10A5L5R127J101T5Kind0Row1952 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1952_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1953_sub : n41SharedS10A5L5R127J101T5Kind0Row1953 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1953_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1954_sub : n41SharedS10A5L5R127J101T5Kind0Row1954 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1954_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1955_sub : n41SharedS10A5L5R127J101T5Kind0Row1955 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1955_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1959_sub : n41SharedS10A5L5R127J101T5Kind0Row1959 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1959_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1960_sub : n41SharedS10A5L5R127J101T5Kind0Row1960 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1960_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1961_sub : n41SharedS10A5L5R127J101T5Kind0Row1961 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1961_sub
end ProofLab.Erdos1011N41
