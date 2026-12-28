import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2494 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2495 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2500 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2501 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2505 : Erdos1011Row := ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2508 : Erdos1011Row := ⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2509 : Erdos1011Row := ⟨[(67, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2510 : Erdos1011Row := ⟨[(68, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2511 : Erdos1011Row := ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2518 : Erdos1011Row := ⟨[(27, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2519 : Erdos1011Row := ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2520 : Erdos1011Row := ⟨[(29, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk112 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2494,n41SharedS10A6L5StarR127J101T3Kind0Row2495,n41SharedS10A6L5StarR127J101T3Kind0Row2500,n41SharedS10A6L5StarR127J101T3Kind0Row2501,n41SharedS10A6L5StarR127J101T3Kind0Row2505,n41SharedS10A6L5StarR127J101T3Kind0Row2508,n41SharedS10A6L5StarR127J101T3Kind0Row2509,n41SharedS10A6L5StarR127J101T3Kind0Row2510,n41SharedS10A6L5StarR127J101T3Kind0Row2511,n41SharedS10A6L5StarR127J101T3Kind0Row2518,n41SharedS10A6L5StarR127J101T3Kind0Row2519,n41SharedS10A6L5StarR127J101T3Kind0Row2520]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk112_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk112 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2494, 2495, 2500, 2501, 2505, 2508, 2509, 2510, 2511, 2518, 2519, 2520] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk112, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk112_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2494_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2494 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2494_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2495_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2495 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2495_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2500_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2500 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2500_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2501_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2501 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2501_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2505_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2505 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2505_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2508_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2508 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2508_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2509_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2509 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2509_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2510_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2510 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2510_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2511_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2511 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2511_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2518_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2518 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2518_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2519_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2519 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2519_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2520_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2520 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2520_sub
end ProofLab.Erdos1011N41
