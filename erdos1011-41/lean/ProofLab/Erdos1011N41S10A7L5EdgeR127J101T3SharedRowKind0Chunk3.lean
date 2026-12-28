import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row202 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row234 : Erdos1011Row := ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row237 : Erdos1011Row := ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row238 : Erdos1011Row := ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row243 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row252 : Erdos1011Row := ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row253 : Erdos1011Row := ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row274 : Erdos1011Row := ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row279 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row280 : Erdos1011Row := ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row289 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row300 : Erdos1011Row := ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row202,n41SharedS10A7L5EdgeR127J101T3Kind0Row234,n41SharedS10A7L5EdgeR127J101T3Kind0Row237,n41SharedS10A7L5EdgeR127J101T3Kind0Row238,n41SharedS10A7L5EdgeR127J101T3Kind0Row243,n41SharedS10A7L5EdgeR127J101T3Kind0Row252,n41SharedS10A7L5EdgeR127J101T3Kind0Row253,n41SharedS10A7L5EdgeR127J101T3Kind0Row274,n41SharedS10A7L5EdgeR127J101T3Kind0Row279,n41SharedS10A7L5EdgeR127J101T3Kind0Row280,n41SharedS10A7L5EdgeR127J101T3Kind0Row289,n41SharedS10A7L5EdgeR127J101T3Kind0Row300]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [202, 234, 237, 238, 243, 252, 253, 274, 279, 280, 289, 300] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row202_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row202 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row202_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row234_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row234 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row234_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row237_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row237 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row237_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row238_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row238 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row238_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row243_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row243 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row243_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row252_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row252 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row252_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row253_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row253 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row253_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row274_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row274 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row274_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row279_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row279 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row279_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row280_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row280 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row280_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row289_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row289 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row289_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row300_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row300 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row300_sub
end ProofLab.Erdos1011N41
