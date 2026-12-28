import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2341 : Erdos1011Row := ⟨[(58, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2348 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2352 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2360 : Erdos1011Row := ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2363 : Erdos1011Row := ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2368 : Erdos1011Row := ⟨[(58, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2377 : Erdos1011Row := ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2380 : Erdos1011Row := ⟨[(47, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk56 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2336,n41SharedS10A6L5StarR511J229T2Kind0Row2337,n41SharedS10A6L5StarR511J229T2Kind0Row2341,n41SharedS10A6L5StarR511J229T2Kind0Row2347,n41SharedS10A6L5StarR511J229T2Kind0Row2348,n41SharedS10A6L5StarR511J229T2Kind0Row2352,n41SharedS10A6L5StarR511J229T2Kind0Row2359,n41SharedS10A6L5StarR511J229T2Kind0Row2360,n41SharedS10A6L5StarR511J229T2Kind0Row2363,n41SharedS10A6L5StarR511J229T2Kind0Row2368,n41SharedS10A6L5StarR511J229T2Kind0Row2377,n41SharedS10A6L5StarR511J229T2Kind0Row2380]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk56_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk56 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2336, 2337, 2341, 2347, 2348, 2352, 2359, 2360, 2363, 2368, 2377, 2380] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk56, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk56_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2336_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2336 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2336_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2337_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2337 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2337_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2341_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2341 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2341_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2347_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2347 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2347_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2348_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2348 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2348_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2352_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2352 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2352_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2359_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2359 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2359_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2360_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2360 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2360_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2363_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2363 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2363_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2368_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2368 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2368_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2377_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2377 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2377_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2380_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2380 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk56_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2380_sub
end ProofLab.Erdos1011N41
