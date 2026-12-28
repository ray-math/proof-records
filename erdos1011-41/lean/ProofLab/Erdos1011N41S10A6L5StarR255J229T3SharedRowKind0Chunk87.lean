import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2354 : Erdos1011Row := ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2355 : Erdos1011Row := ⟨[(79, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2358 : Erdos1011Row := ⟨[(14, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2360 : Erdos1011Row := ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2363 : Erdos1011Row := ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2368 : Erdos1011Row := ⟨[(58, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2369 : Erdos1011Row := ⟨[(59, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2370 : Erdos1011Row := ⟨[(78, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2371 : Erdos1011Row := ⟨[(79, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2377 : Erdos1011Row := ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2378 : Erdos1011Row := ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk87 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2354,n41SharedS10A6L5StarR255J229T3Kind0Row2355,n41SharedS10A6L5StarR255J229T3Kind0Row2358,n41SharedS10A6L5StarR255J229T3Kind0Row2359,n41SharedS10A6L5StarR255J229T3Kind0Row2360,n41SharedS10A6L5StarR255J229T3Kind0Row2363,n41SharedS10A6L5StarR255J229T3Kind0Row2368,n41SharedS10A6L5StarR255J229T3Kind0Row2369,n41SharedS10A6L5StarR255J229T3Kind0Row2370,n41SharedS10A6L5StarR255J229T3Kind0Row2371,n41SharedS10A6L5StarR255J229T3Kind0Row2377,n41SharedS10A6L5StarR255J229T3Kind0Row2378]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk87_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk87 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2354, 2355, 2358, 2359, 2360, 2363, 2368, 2369, 2370, 2371, 2377, 2378] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk87, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk87_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2354_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2354 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2354_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2355_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2355 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2355_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2358_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2358 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2358_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2359_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2359 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2359_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2360_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2360 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2360_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2363_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2363 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2363_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2368_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2368 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2368_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2369_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2369 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2369_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2370_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2370 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2370_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2371_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2371 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2371_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2377_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2377 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2377_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2378_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2378 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk87_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2378_sub
end ProofLab.Erdos1011N41
