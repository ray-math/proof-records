import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2447 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2449 : Erdos1011Row := ⟨[(7, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2450 : Erdos1011Row := ⟨[(8, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2451 : Erdos1011Row := ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2464 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2490 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2491 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2523 : Erdos1011Row := ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2526 : Erdos1011Row := ⟨[(67, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2531 : Erdos1011Row := ⟨[(89, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2535 : Erdos1011Row := ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2536 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2447,n41SharedS10A7L5EdgeR127J101T3Kind0Row2449,n41SharedS10A7L5EdgeR127J101T3Kind0Row2450,n41SharedS10A7L5EdgeR127J101T3Kind0Row2451,n41SharedS10A7L5EdgeR127J101T3Kind0Row2464,n41SharedS10A7L5EdgeR127J101T3Kind0Row2490,n41SharedS10A7L5EdgeR127J101T3Kind0Row2491,n41SharedS10A7L5EdgeR127J101T3Kind0Row2523,n41SharedS10A7L5EdgeR127J101T3Kind0Row2526,n41SharedS10A7L5EdgeR127J101T3Kind0Row2531,n41SharedS10A7L5EdgeR127J101T3Kind0Row2535,n41SharedS10A7L5EdgeR127J101T3Kind0Row2536]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2447, 2449, 2450, 2451, 2464, 2490, 2491, 2523, 2526, 2531, 2535, 2536] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2447_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2447 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2447_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2449_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2449 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2449_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2450_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2450 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2450_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2451_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2451 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2451_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2464_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2464 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2464_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2490_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2490 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2490_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2491_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2491 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2491_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2523_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2523 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2523_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2526_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2526 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2526_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2531_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2531 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2531_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2535_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2535 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2535_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2536_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2536 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2536_sub
end ProofLab.Erdos1011N41
