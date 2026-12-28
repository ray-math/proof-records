import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row2446 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2447 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2451 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2453 : Erdos1011Row := ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2457 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2460 : Erdos1011Row := ⟨[(8, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2462 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2463 : Erdos1011Row := ⟨[(37, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2469 : Erdos1011Row := ⟨[(78, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2474 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2475 : Erdos1011Row := ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2479 : Erdos1011Row := ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk66 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row2446,n41SharedS10A6L5StarR509J229T3Kind0Row2447,n41SharedS10A6L5StarR509J229T3Kind0Row2451,n41SharedS10A6L5StarR509J229T3Kind0Row2453,n41SharedS10A6L5StarR509J229T3Kind0Row2457,n41SharedS10A6L5StarR509J229T3Kind0Row2460,n41SharedS10A6L5StarR509J229T3Kind0Row2462,n41SharedS10A6L5StarR509J229T3Kind0Row2463,n41SharedS10A6L5StarR509J229T3Kind0Row2469,n41SharedS10A6L5StarR509J229T3Kind0Row2474,n41SharedS10A6L5StarR509J229T3Kind0Row2475,n41SharedS10A6L5StarR509J229T3Kind0Row2479]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk66_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [2446, 2447, 2451, 2453, 2457, 2460, 2462, 2463, 2469, 2474, 2475, 2479] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk66, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk66_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2446_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2446 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2446_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2447_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2447 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2447_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2451_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2451 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2451_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2453_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2453 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2453_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2457_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2457 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2457_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2460_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2460 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2460_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2462_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2462 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2462_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2463_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2463 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2463_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2469_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2469 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2469_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2474_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2474 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2474_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2475_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2475 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2475_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2479_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2479 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2479_sub
end ProofLab.Erdos1011N41
