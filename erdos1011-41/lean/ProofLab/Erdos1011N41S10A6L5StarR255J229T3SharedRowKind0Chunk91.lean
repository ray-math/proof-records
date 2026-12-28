import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2452 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2453 : Erdos1011Row := ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2454 : Erdos1011Row := ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2457 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2460 : Erdos1011Row := ⟨[(8, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2461 : Erdos1011Row := ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2462 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2463 : Erdos1011Row := ⟨[(37, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2467 : Erdos1011Row := ⟨[(68, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2468 : Erdos1011Row := ⟨[(69, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2469 : Erdos1011Row := ⟨[(78, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2470 : Erdos1011Row := ⟨[(79, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk91 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2452,n41SharedS10A6L5StarR255J229T3Kind0Row2453,n41SharedS10A6L5StarR255J229T3Kind0Row2454,n41SharedS10A6L5StarR255J229T3Kind0Row2457,n41SharedS10A6L5StarR255J229T3Kind0Row2460,n41SharedS10A6L5StarR255J229T3Kind0Row2461,n41SharedS10A6L5StarR255J229T3Kind0Row2462,n41SharedS10A6L5StarR255J229T3Kind0Row2463,n41SharedS10A6L5StarR255J229T3Kind0Row2467,n41SharedS10A6L5StarR255J229T3Kind0Row2468,n41SharedS10A6L5StarR255J229T3Kind0Row2469,n41SharedS10A6L5StarR255J229T3Kind0Row2470]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk91_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk91 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2452, 2453, 2454, 2457, 2460, 2461, 2462, 2463, 2467, 2468, 2469, 2470] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk91, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk91_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2452_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2452 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2452_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2453_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2453 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2453_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2454_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2454 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2454_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2457_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2457 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2457_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2460_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2460 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2460_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2461_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2461 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2461_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2462_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2462 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2462_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2463_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2463 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2463_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2467_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2467 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2467_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2468_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2468 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2468_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2469_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2469 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2469_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2470_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2470 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2470_sub
end ProofLab.Erdos1011N41
