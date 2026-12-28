import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2537 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2539 : Erdos1011Row := ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2540 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2545 : Erdos1011Row := ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2547 : Erdos1011Row := ⟨[(89, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2567 : Erdos1011Row := ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2568 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2569 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2584 : Erdos1011Row := ⟨[(7, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2585 : Erdos1011Row := ⟨[(8, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2586 : Erdos1011Row := ⟨[(9, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2587 : Erdos1011Row := ⟨[(25, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2537,n41SharedS10A7L5EdgeR127J101T3Kind0Row2539,n41SharedS10A7L5EdgeR127J101T3Kind0Row2540,n41SharedS10A7L5EdgeR127J101T3Kind0Row2545,n41SharedS10A7L5EdgeR127J101T3Kind0Row2547,n41SharedS10A7L5EdgeR127J101T3Kind0Row2567,n41SharedS10A7L5EdgeR127J101T3Kind0Row2568,n41SharedS10A7L5EdgeR127J101T3Kind0Row2569,n41SharedS10A7L5EdgeR127J101T3Kind0Row2584,n41SharedS10A7L5EdgeR127J101T3Kind0Row2585,n41SharedS10A7L5EdgeR127J101T3Kind0Row2586,n41SharedS10A7L5EdgeR127J101T3Kind0Row2587]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2537, 2539, 2540, 2545, 2547, 2567, 2568, 2569, 2584, 2585, 2586, 2587] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2537_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2537 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2537_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2539_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2539 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2539_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2540_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2540 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2540_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2545_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2545 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2545_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2547_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2547 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2547_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2567_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2567 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2567_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2568_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2568 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2568_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2569_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2569 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2569_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2584_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2584 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2584_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2585_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2585 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2585_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2586_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2586 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2586_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2587_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2587 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2587_sub
end ProofLab.Erdos1011N41
