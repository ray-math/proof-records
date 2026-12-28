import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row2384 : Erdos1011Row := ⟨[(58, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2386 : Erdos1011Row := ⟨[(78, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2393 : Erdos1011Row := ⟨[(78, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2404 : Erdos1011Row := ⟨[(78, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2409 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2415 : Erdos1011Row := ⟨[(78, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2421 : Erdos1011Row := ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk57 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row2384,n41SharedS10A6L5StarR511J229T2Kind0Row2386,n41SharedS10A6L5StarR511J229T2Kind0Row2393,n41SharedS10A6L5StarR511J229T2Kind0Row2399,n41SharedS10A6L5StarR511J229T2Kind0Row2402,n41SharedS10A6L5StarR511J229T2Kind0Row2404,n41SharedS10A6L5StarR511J229T2Kind0Row2408,n41SharedS10A6L5StarR511J229T2Kind0Row2409,n41SharedS10A6L5StarR511J229T2Kind0Row2415,n41SharedS10A6L5StarR511J229T2Kind0Row2421,n41SharedS10A6L5StarR511J229T2Kind0Row2433,n41SharedS10A6L5StarR511J229T2Kind0Row2437]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk57_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [2384, 2386, 2393, 2399, 2402, 2404, 2408, 2409, 2415, 2421, 2433, 2437] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk57, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk57_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2384_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2384 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2384_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2386_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2386 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2386_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2393_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2393 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2393_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2399_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2399 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2399_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2402_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2402 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2402_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2404_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2404 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2404_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2408_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2408 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2408_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2409_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2409 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2409_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2415_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2415 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2415_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2421_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2421 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2421_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2433_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2433_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row2437_sub : n41SharedS10A6L5StarR511J229T2Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row2437_sub
end ProofLab.Erdos1011N41
