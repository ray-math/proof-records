import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1955 : Erdos1011Row := ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1956 : Erdos1011Row := ⟨[(78, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1957 : Erdos1011Row := ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1958 : Erdos1011Row := ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1959 : Erdos1011Row := ⟨[(1004, (1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1960 : Erdos1011Row := ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1961 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1962 : Erdos1011Row := ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1963 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1964 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1965 : Erdos1011Row := ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1967 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk84 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1955,n41SharedS10A5L5R127J101T2Kind0Row1956,n41SharedS10A5L5R127J101T2Kind0Row1957,n41SharedS10A5L5R127J101T2Kind0Row1958,n41SharedS10A5L5R127J101T2Kind0Row1959,n41SharedS10A5L5R127J101T2Kind0Row1960,n41SharedS10A5L5R127J101T2Kind0Row1961,n41SharedS10A5L5R127J101T2Kind0Row1962,n41SharedS10A5L5R127J101T2Kind0Row1963,n41SharedS10A5L5R127J101T2Kind0Row1964,n41SharedS10A5L5R127J101T2Kind0Row1965,n41SharedS10A5L5R127J101T2Kind0Row1967]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk84_eq : n41SharedS10A5L5R127J101T2Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1967] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk84_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk84, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk84_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1955_sub : n41SharedS10A5L5R127J101T2Kind0Row1955 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1955_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1956_sub : n41SharedS10A5L5R127J101T2Kind0Row1956 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1956_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1957_sub : n41SharedS10A5L5R127J101T2Kind0Row1957 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1957_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1958_sub : n41SharedS10A5L5R127J101T2Kind0Row1958 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1958_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1959_sub : n41SharedS10A5L5R127J101T2Kind0Row1959 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1959_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1960_sub : n41SharedS10A5L5R127J101T2Kind0Row1960 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1960_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1961_sub : n41SharedS10A5L5R127J101T2Kind0Row1961 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1961_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1962_sub : n41SharedS10A5L5R127J101T2Kind0Row1962 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1962_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1963_sub : n41SharedS10A5L5R127J101T2Kind0Row1963 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1963_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1964_sub : n41SharedS10A5L5R127J101T2Kind0Row1964 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1964_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1965_sub : n41SharedS10A5L5R127J101T2Kind0Row1965 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1965_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1967_sub : n41SharedS10A5L5R127J101T2Kind0Row1967 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1967_sub
end ProofLab.Erdos1011N41
