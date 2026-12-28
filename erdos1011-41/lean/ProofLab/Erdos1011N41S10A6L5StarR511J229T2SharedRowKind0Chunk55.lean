import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2305 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2309 : Erdos1011Row := ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2315 : Erdos1011Row := ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2318 : Erdos1011Row := ⟨[(8, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2320 : Erdos1011Row := ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2321 : Erdos1011Row := ⟨[(37, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2325 : Erdos1011Row := ⟨[(58, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2327 : Erdos1011Row := ⟨[(78, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2333 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk55 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2299,n41SharedS10A6L5StarR511J229T2Kind0Row2304,n41SharedS10A6L5StarR511J229T2Kind0Row2305,n41SharedS10A6L5StarR511J229T2Kind0Row2309,n41SharedS10A6L5StarR511J229T2Kind0Row2315,n41SharedS10A6L5StarR511J229T2Kind0Row2318,n41SharedS10A6L5StarR511J229T2Kind0Row2320,n41SharedS10A6L5StarR511J229T2Kind0Row2321,n41SharedS10A6L5StarR511J229T2Kind0Row2325,n41SharedS10A6L5StarR511J229T2Kind0Row2327,n41SharedS10A6L5StarR511J229T2Kind0Row2332,n41SharedS10A6L5StarR511J229T2Kind0Row2333]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk55_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2299, 2304, 2305, 2309, 2315, 2318, 2320, 2321, 2325, 2327, 2332, 2333] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk55, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk55_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2299_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2299 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2299_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2304_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2304 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2304_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2305_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2305 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2305_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2309_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2309 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2309_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2315_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2315 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2315_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2318_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2318 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2318_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2320_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2320 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2320_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2321_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2321 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2321_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2325_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2325 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2325_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2327_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2327 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2327_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2332_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2332 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2332_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2333_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2333 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2333_sub
end ProofLab.Erdos1011N41
