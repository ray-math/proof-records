import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1939 : Erdos1011Row := ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1940 : Erdos1011Row := ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1942 : Erdos1011Row := ⟨[(27, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1944 : Erdos1011Row := ⟨[(29, (1 : Int)), (1000, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1950 : Erdos1011Row := ⟨[(7, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1951 : Erdos1011Row := ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1952 : Erdos1011Row := ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1954 : Erdos1011Row := ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1955 : Erdos1011Row := ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1967 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1968 : Erdos1011Row := ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1969 : Erdos1011Row := ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk75 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1939,n41SharedS10A5L5R253J101T3Kind0Row1940,n41SharedS10A5L5R253J101T3Kind0Row1942,n41SharedS10A5L5R253J101T3Kind0Row1944,n41SharedS10A5L5R253J101T3Kind0Row1950,n41SharedS10A5L5R253J101T3Kind0Row1951,n41SharedS10A5L5R253J101T3Kind0Row1952,n41SharedS10A5L5R253J101T3Kind0Row1954,n41SharedS10A5L5R253J101T3Kind0Row1955,n41SharedS10A5L5R253J101T3Kind0Row1967,n41SharedS10A5L5R253J101T3Kind0Row1968,n41SharedS10A5L5R253J101T3Kind0Row1969]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk75_eq : n41SharedS10A5L5R253J101T3Kind0Chunk75 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1939, 1940, 1942, 1944, 1950, 1951, 1952, 1954, 1955, 1967, 1968, 1969] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk75_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk75, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk75_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1939_sub : n41SharedS10A5L5R253J101T3Kind0Row1939 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1939_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1940_sub : n41SharedS10A5L5R253J101T3Kind0Row1940 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1940_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1942_sub : n41SharedS10A5L5R253J101T3Kind0Row1942 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1942_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1944_sub : n41SharedS10A5L5R253J101T3Kind0Row1944 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1944_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1950_sub : n41SharedS10A5L5R253J101T3Kind0Row1950 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1950_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1951_sub : n41SharedS10A5L5R253J101T3Kind0Row1951 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1951_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1952_sub : n41SharedS10A5L5R253J101T3Kind0Row1952 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1952_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1954_sub : n41SharedS10A5L5R253J101T3Kind0Row1954 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1954_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1955_sub : n41SharedS10A5L5R253J101T3Kind0Row1955 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1955_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1967_sub : n41SharedS10A5L5R253J101T3Kind0Row1967 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1967_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1968_sub : n41SharedS10A5L5R253J101T3Kind0Row1968 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1968_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1969_sub : n41SharedS10A5L5R253J101T3Kind0Row1969 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1969_sub
end ProofLab.Erdos1011N41
