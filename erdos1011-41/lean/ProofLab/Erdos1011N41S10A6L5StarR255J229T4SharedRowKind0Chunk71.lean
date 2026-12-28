import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2360 : Erdos1011Row := ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2369 : Erdos1011Row := ⟨[(59, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2378 : Erdos1011Row := ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2379 : Erdos1011Row := ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2380 : Erdos1011Row := ⟨[(47, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2384 : Erdos1011Row := ⟨[(58, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2385 : Erdos1011Row := ⟨[(59, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2386 : Erdos1011Row := ⟨[(78, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2400 : Erdos1011Row := ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk71 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2359,n41SharedS10A6L5StarR255J229T4Kind0Row2360,n41SharedS10A6L5StarR255J229T4Kind0Row2369,n41SharedS10A6L5StarR255J229T4Kind0Row2378,n41SharedS10A6L5StarR255J229T4Kind0Row2379,n41SharedS10A6L5StarR255J229T4Kind0Row2380,n41SharedS10A6L5StarR255J229T4Kind0Row2384,n41SharedS10A6L5StarR255J229T4Kind0Row2385,n41SharedS10A6L5StarR255J229T4Kind0Row2386,n41SharedS10A6L5StarR255J229T4Kind0Row2399,n41SharedS10A6L5StarR255J229T4Kind0Row2400,n41SharedS10A6L5StarR255J229T4Kind0Row2402]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk71_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2359, 2360, 2369, 2378, 2379, 2380, 2384, 2385, 2386, 2399, 2400, 2402] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk71, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk71_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2359_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2359 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2359_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2360_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2360 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2360_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2369_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2369 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2369_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2378_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2378 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2378_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2379_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2379 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2379_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2380_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2380 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2380_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2384_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2384 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2384_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2385_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2385 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2385_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2386_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2386 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2386_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2399_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2399 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2399_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2400_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2400 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2400_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2402_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2402 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2402_sub
end ProofLab.Erdos1011N41
