import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2403 : Erdos1011Row := ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2405 : Erdos1011Row := ⟨[(79, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2409 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2421 : Erdos1011Row := ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2422 : Erdos1011Row := ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2425 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2426 : Erdos1011Row := ⟨[(78, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2427 : Erdos1011Row := ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk72 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2403,n41SharedS10A6L5StarR255J229T4Kind0Row2405,n41SharedS10A6L5StarR255J229T4Kind0Row2408,n41SharedS10A6L5StarR255J229T4Kind0Row2409,n41SharedS10A6L5StarR255J229T4Kind0Row2421,n41SharedS10A6L5StarR255J229T4Kind0Row2422,n41SharedS10A6L5StarR255J229T4Kind0Row2425,n41SharedS10A6L5StarR255J229T4Kind0Row2426,n41SharedS10A6L5StarR255J229T4Kind0Row2427,n41SharedS10A6L5StarR255J229T4Kind0Row2433,n41SharedS10A6L5StarR255J229T4Kind0Row2434,n41SharedS10A6L5StarR255J229T4Kind0Row2437]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk72_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk72 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2403, 2405, 2408, 2409, 2421, 2422, 2425, 2426, 2427, 2433, 2434, 2437] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk72, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk72_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2403_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2403 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2403_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2405_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2405 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2405_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2408_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2408 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2408_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2409_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2409 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2409_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2421_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2421 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2421_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2422_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2422 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2422_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2425_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2425 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2425_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2426_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2426 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2426_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2427_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2427 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2427_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2433_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2433_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2434_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2434 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2434_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2437_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk72_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2437_sub
end ProofLab.Erdos1011N41
