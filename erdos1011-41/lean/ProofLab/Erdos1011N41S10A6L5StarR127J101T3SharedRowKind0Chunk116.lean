import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2581 : Erdos1011Row := ⟨[(57, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2583 : Erdos1011Row := ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2584 : Erdos1011Row := ⟨[(67, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2585 : Erdos1011Row := ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2586 : Erdos1011Row := ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2588 : Erdos1011Row := ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2589 : Erdos1011Row := ⟨[(89, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2591 : Erdos1011Row := ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2592 : Erdos1011Row := ⟨[(36, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2597 : Erdos1011Row := ⟨[(57, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2598 : Erdos1011Row := ⟨[(58, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk116 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2581,n41SharedS10A6L5StarR127J101T3Kind0Row2582,n41SharedS10A6L5StarR127J101T3Kind0Row2583,n41SharedS10A6L5StarR127J101T3Kind0Row2584,n41SharedS10A6L5StarR127J101T3Kind0Row2585,n41SharedS10A6L5StarR127J101T3Kind0Row2586,n41SharedS10A6L5StarR127J101T3Kind0Row2588,n41SharedS10A6L5StarR127J101T3Kind0Row2589,n41SharedS10A6L5StarR127J101T3Kind0Row2591,n41SharedS10A6L5StarR127J101T3Kind0Row2592,n41SharedS10A6L5StarR127J101T3Kind0Row2597,n41SharedS10A6L5StarR127J101T3Kind0Row2598]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk116_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk116 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2581, 2582, 2583, 2584, 2585, 2586, 2588, 2589, 2591, 2592, 2597, 2598] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk116, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk116_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2581_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2581 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2581_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2582_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2582 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2582_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2583_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2583 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2583_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2584_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2584 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2584_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2585_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2585 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2585_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2586_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2586 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2586_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2588_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2588 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2588_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2589_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2589 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2589_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2591_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2591 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2591_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2592_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2592 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2592_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2597_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2597 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2597_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2598_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2598 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2598_sub
end ProofLab.Erdos1011N41
