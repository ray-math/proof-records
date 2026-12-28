import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row2561 : Erdos1011Row := ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2566 : Erdos1011Row := ⟨[(58, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2569 : Erdos1011Row := ⟨[(68, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2571 : Erdos1011Row := ⟨[(78, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2578 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2579 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2583 : Erdos1011Row := ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2585 : Erdos1011Row := ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2586 : Erdos1011Row := ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2587 : Erdos1011Row := ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2591 : Erdos1011Row := ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk69 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row2561,n41SharedS10A6L5StarR509J229T3Kind0Row2566,n41SharedS10A6L5StarR509J229T3Kind0Row2569,n41SharedS10A6L5StarR509J229T3Kind0Row2571,n41SharedS10A6L5StarR509J229T3Kind0Row2578,n41SharedS10A6L5StarR509J229T3Kind0Row2579,n41SharedS10A6L5StarR509J229T3Kind0Row2582,n41SharedS10A6L5StarR509J229T3Kind0Row2583,n41SharedS10A6L5StarR509J229T3Kind0Row2585,n41SharedS10A6L5StarR509J229T3Kind0Row2586,n41SharedS10A6L5StarR509J229T3Kind0Row2587,n41SharedS10A6L5StarR509J229T3Kind0Row2591]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk69_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk69 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [2561, 2566, 2569, 2571, 2578, 2579, 2582, 2583, 2585, 2586, 2587, 2591] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk69, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk69_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2561_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2561 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2561_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2566_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2566 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2566_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2569_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2569 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2569_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2571_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2571 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2571_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2578_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2578 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2578_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2579_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2579 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2579_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2582_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2582 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2582_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2583_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2583 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2583_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2585_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2585 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2585_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2586_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2586 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2586_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2587_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2587 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2587_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2591_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2591 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk69_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2591_sub
end ProofLab.Erdos1011N41
