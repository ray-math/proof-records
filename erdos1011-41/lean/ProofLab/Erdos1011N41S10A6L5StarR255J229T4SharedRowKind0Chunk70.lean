import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2325 : Erdos1011Row := ⟨[(58, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2326 : Erdos1011Row := ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2333 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2342 : Erdos1011Row := ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2348 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2353 : Erdos1011Row := ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2354 : Erdos1011Row := ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2358 : Erdos1011Row := ⟨[(14, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk70 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2325,n41SharedS10A6L5StarR255J229T4Kind0Row2326,n41SharedS10A6L5StarR255J229T4Kind0Row2332,n41SharedS10A6L5StarR255J229T4Kind0Row2333,n41SharedS10A6L5StarR255J229T4Kind0Row2336,n41SharedS10A6L5StarR255J229T4Kind0Row2337,n41SharedS10A6L5StarR255J229T4Kind0Row2342,n41SharedS10A6L5StarR255J229T4Kind0Row2347,n41SharedS10A6L5StarR255J229T4Kind0Row2348,n41SharedS10A6L5StarR255J229T4Kind0Row2353,n41SharedS10A6L5StarR255J229T4Kind0Row2354,n41SharedS10A6L5StarR255J229T4Kind0Row2358]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk70_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk70 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2325, 2326, 2332, 2333, 2336, 2337, 2342, 2347, 2348, 2353, 2354, 2358] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk70, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk70_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2325_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2325 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2325_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2326_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2326 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2326_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2332_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2332 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2332_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2333_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2333 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2333_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2336_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2336 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2336_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2337_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2337 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2337_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2342_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2342 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2342_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2347_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2347 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2347_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2348_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2348 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2348_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2353_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2353 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2353_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2354_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2354 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2354_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2358_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2358 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2358_sub
end ProofLab.Erdos1011N41
