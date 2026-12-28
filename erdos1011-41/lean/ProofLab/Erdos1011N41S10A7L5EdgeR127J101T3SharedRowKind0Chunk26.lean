import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2280 : Erdos1011Row := ⟨[(7, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2281 : Erdos1011Row := ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2282 : Erdos1011Row := ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2284 : Erdos1011Row := ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2285 : Erdos1011Row := ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2286 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2307 : Erdos1011Row := ⟨[(7, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2308 : Erdos1011Row := ⟨[(8, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2309 : Erdos1011Row := ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2310 : Erdos1011Row := ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2322 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2348 : Erdos1011Row := ⟨[(14, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2280,n41SharedS10A7L5EdgeR127J101T3Kind0Row2281,n41SharedS10A7L5EdgeR127J101T3Kind0Row2282,n41SharedS10A7L5EdgeR127J101T3Kind0Row2284,n41SharedS10A7L5EdgeR127J101T3Kind0Row2285,n41SharedS10A7L5EdgeR127J101T3Kind0Row2286,n41SharedS10A7L5EdgeR127J101T3Kind0Row2307,n41SharedS10A7L5EdgeR127J101T3Kind0Row2308,n41SharedS10A7L5EdgeR127J101T3Kind0Row2309,n41SharedS10A7L5EdgeR127J101T3Kind0Row2310,n41SharedS10A7L5EdgeR127J101T3Kind0Row2322,n41SharedS10A7L5EdgeR127J101T3Kind0Row2348]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2280, 2281, 2282, 2284, 2285, 2286, 2307, 2308, 2309, 2310, 2322, 2348] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2280_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2280 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2280_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2281_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2281 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2281_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2282_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2282 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2282_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2284_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2284 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2284_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2285_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2285 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2285_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2286_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2286 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2286_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2307_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2307 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2307_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2308_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2308 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2308_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2309_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2309 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2309_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2310_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2310 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2310_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2322_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2322 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2322_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2348_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2348 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2348_sub
end ProofLab.Erdos1011N41
