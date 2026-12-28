import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2171 : Erdos1011Row := ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2172 : Erdos1011Row := ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2180 : Erdos1011Row := ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2181 : Erdos1011Row := ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2182 : Erdos1011Row := ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2183 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2184 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2187 : Erdos1011Row := ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2188 : Erdos1011Row := ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2189 : Erdos1011Row := ⟨[(8, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2190 : Erdos1011Row := ⟨[(9, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2203 : Erdos1011Row := ⟨[(38, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2171,n41SharedS10A7L5EdgeR127J101T3Kind0Row2172,n41SharedS10A7L5EdgeR127J101T3Kind0Row2180,n41SharedS10A7L5EdgeR127J101T3Kind0Row2181,n41SharedS10A7L5EdgeR127J101T3Kind0Row2182,n41SharedS10A7L5EdgeR127J101T3Kind0Row2183,n41SharedS10A7L5EdgeR127J101T3Kind0Row2184,n41SharedS10A7L5EdgeR127J101T3Kind0Row2187,n41SharedS10A7L5EdgeR127J101T3Kind0Row2188,n41SharedS10A7L5EdgeR127J101T3Kind0Row2189,n41SharedS10A7L5EdgeR127J101T3Kind0Row2190,n41SharedS10A7L5EdgeR127J101T3Kind0Row2203]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2171, 2172, 2180, 2181, 2182, 2183, 2184, 2187, 2188, 2189, 2190, 2203] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2171_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2171 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2171_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2172_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2172 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2172_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2180_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2180 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2180_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2181_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2181 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2181_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2182_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2182 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2182_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2183_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2183 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2183_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2184_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2184 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2184_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2187_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2187 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2187_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2188_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2188 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2188_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2189_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2189 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2189_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2190_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2190 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2190_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2203_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2203 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2203_sub
end ProofLab.Erdos1011N41
