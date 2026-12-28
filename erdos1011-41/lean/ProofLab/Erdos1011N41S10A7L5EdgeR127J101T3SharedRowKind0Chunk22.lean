import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1980 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1981 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2011 : Erdos1011Row := ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2012 : Erdos1011Row := ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2033 : Erdos1011Row := ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2034 : Erdos1011Row := ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2045 : Erdos1011Row := ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2046 : Erdos1011Row := ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2049 : Erdos1011Row := ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2050 : Erdos1011Row := ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2069 : Erdos1011Row := ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2072 : Erdos1011Row := ⟨[(8, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row1980,n41SharedS10A7L5EdgeR127J101T3Kind0Row1981,n41SharedS10A7L5EdgeR127J101T3Kind0Row2011,n41SharedS10A7L5EdgeR127J101T3Kind0Row2012,n41SharedS10A7L5EdgeR127J101T3Kind0Row2033,n41SharedS10A7L5EdgeR127J101T3Kind0Row2034,n41SharedS10A7L5EdgeR127J101T3Kind0Row2045,n41SharedS10A7L5EdgeR127J101T3Kind0Row2046,n41SharedS10A7L5EdgeR127J101T3Kind0Row2049,n41SharedS10A7L5EdgeR127J101T3Kind0Row2050,n41SharedS10A7L5EdgeR127J101T3Kind0Row2069,n41SharedS10A7L5EdgeR127J101T3Kind0Row2072]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [1980, 1981, 2011, 2012, 2033, 2034, 2045, 2046, 2049, 2050, 2069, 2072] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1980_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1980 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1980_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1981_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1981 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1981_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2011_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2011 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2011_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2012_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2012 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2012_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2033_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2033 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2033_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2034_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2034 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2034_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2045_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2045 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2045_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2046_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2046 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2046_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2049_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2049 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2049_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2050_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2050 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2050_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2069_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2069 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2069_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2072_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2072 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2072_sub
end ProofLab.Erdos1011N41
