import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2521 : Erdos1011Row := ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2524 : Erdos1011Row := ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2525 : Erdos1011Row := ⟨[(67, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2526 : Erdos1011Row := ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2527 : Erdos1011Row := ⟨[(69, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2533 : Erdos1011Row := ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2534 : Erdos1011Row := ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2535 : Erdos1011Row := ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2536 : Erdos1011Row := ⟨[(67, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2537 : Erdos1011Row := ⟨[(68, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2538 : Erdos1011Row := ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2539 : Erdos1011Row := ⟨[(78, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk113 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2521,n41SharedS10A6L5StarR127J101T3Kind0Row2524,n41SharedS10A6L5StarR127J101T3Kind0Row2525,n41SharedS10A6L5StarR127J101T3Kind0Row2526,n41SharedS10A6L5StarR127J101T3Kind0Row2527,n41SharedS10A6L5StarR127J101T3Kind0Row2533,n41SharedS10A6L5StarR127J101T3Kind0Row2534,n41SharedS10A6L5StarR127J101T3Kind0Row2535,n41SharedS10A6L5StarR127J101T3Kind0Row2536,n41SharedS10A6L5StarR127J101T3Kind0Row2537,n41SharedS10A6L5StarR127J101T3Kind0Row2538,n41SharedS10A6L5StarR127J101T3Kind0Row2539]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk113_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk113 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2521, 2524, 2525, 2526, 2527, 2533, 2534, 2535, 2536, 2537, 2538, 2539] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk113, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk113_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2521_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2521 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2521_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2524_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2524 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2524_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2525_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2525 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2525_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2526_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2526 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2526_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2527_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2527 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2527_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2533_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2533 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2533_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2534_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2534 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2534_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2535_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2535 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2535_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2536_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2536 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2536_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2537_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2537 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2537_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2538_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2538_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2539_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2539 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2539_sub
end ProofLab.Erdos1011N41
