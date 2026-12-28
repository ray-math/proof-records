import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2075 : Erdos1011Row := ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2086 : Erdos1011Row := ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2112 : Erdos1011Row := ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2113 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2114 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2148 : Erdos1011Row := ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2155 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2156 : Erdos1011Row := ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2157 : Erdos1011Row := ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2158 : Erdos1011Row := ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2159 : Erdos1011Row := ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2170 : Erdos1011Row := ⟨[(7, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2075,n41SharedS10A7L5EdgeR127J101T3Kind0Row2086,n41SharedS10A7L5EdgeR127J101T3Kind0Row2112,n41SharedS10A7L5EdgeR127J101T3Kind0Row2113,n41SharedS10A7L5EdgeR127J101T3Kind0Row2114,n41SharedS10A7L5EdgeR127J101T3Kind0Row2148,n41SharedS10A7L5EdgeR127J101T3Kind0Row2155,n41SharedS10A7L5EdgeR127J101T3Kind0Row2156,n41SharedS10A7L5EdgeR127J101T3Kind0Row2157,n41SharedS10A7L5EdgeR127J101T3Kind0Row2158,n41SharedS10A7L5EdgeR127J101T3Kind0Row2159,n41SharedS10A7L5EdgeR127J101T3Kind0Row2170]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2075, 2086, 2112, 2113, 2114, 2148, 2155, 2156, 2157, 2158, 2159, 2170] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2075_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2075 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2075_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2086_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2086 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2086_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2112_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2112 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2112_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2113_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2113 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2113_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2114_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2114 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2114_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2148_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2148 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2148_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2155_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2155 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2155_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2156_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2156 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2156_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2157_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2157 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2157_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2158_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2158 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2158_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2159_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2159 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2159_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2170_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2170 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2170_sub
end ProofLab.Erdos1011N41
