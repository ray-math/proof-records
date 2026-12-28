import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2556 : Erdos1011Row := ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2559 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2560 : Erdos1011Row := ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2561 : Erdos1011Row := ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2578 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2579 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2583 : Erdos1011Row := ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2585 : Erdos1011Row := ⟨[(68, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2586 : Erdos1011Row := ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2587 : Erdos1011Row := ⟨[(78, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2588 : Erdos1011Row := ⟨[(79, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk77 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2556,n41SharedS10A6L5StarR255J229T4Kind0Row2559,n41SharedS10A6L5StarR255J229T4Kind0Row2560,n41SharedS10A6L5StarR255J229T4Kind0Row2561,n41SharedS10A6L5StarR255J229T4Kind0Row2578,n41SharedS10A6L5StarR255J229T4Kind0Row2579,n41SharedS10A6L5StarR255J229T4Kind0Row2582,n41SharedS10A6L5StarR255J229T4Kind0Row2583,n41SharedS10A6L5StarR255J229T4Kind0Row2585,n41SharedS10A6L5StarR255J229T4Kind0Row2586,n41SharedS10A6L5StarR255J229T4Kind0Row2587,n41SharedS10A6L5StarR255J229T4Kind0Row2588]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk77_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2556, 2559, 2560, 2561, 2578, 2579, 2582, 2583, 2585, 2586, 2587, 2588] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk77, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk77_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2556_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2556 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2556_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2559_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2559 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2559_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2560_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2560 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2560_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2561_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2561 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2561_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2578_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2578 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2578_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2579_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2579 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2579_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2582_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2582 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2582_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2583_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2583 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2583_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2585_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2585 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2585_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2586_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2586 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2586_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2587_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2587 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2587_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2588_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2588 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2588_sub
end ProofLab.Erdos1011N41
