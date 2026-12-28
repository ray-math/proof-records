import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row2496 : Erdos1011Row := ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2500 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2501 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2502 : Erdos1011Row := ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2505 : Erdos1011Row := ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2513 : Erdos1011Row := ⟨[(79, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2519 : Erdos1011Row := ⟨[(28, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2521 : Erdos1011Row := ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2522 : Erdos1011Row := ⟨[(47, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2526 : Erdos1011Row := ⟨[(68, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2527 : Erdos1011Row := ⟨[(69, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row2534 : Erdos1011Row := ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk75 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row2496,n41SharedS10A6L5StarR255J229T4Kind0Row2500,n41SharedS10A6L5StarR255J229T4Kind0Row2501,n41SharedS10A6L5StarR255J229T4Kind0Row2502,n41SharedS10A6L5StarR255J229T4Kind0Row2505,n41SharedS10A6L5StarR255J229T4Kind0Row2513,n41SharedS10A6L5StarR255J229T4Kind0Row2519,n41SharedS10A6L5StarR255J229T4Kind0Row2521,n41SharedS10A6L5StarR255J229T4Kind0Row2522,n41SharedS10A6L5StarR255J229T4Kind0Row2526,n41SharedS10A6L5StarR255J229T4Kind0Row2527,n41SharedS10A6L5StarR255J229T4Kind0Row2534]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk75_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk75 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [2496, 2500, 2501, 2502, 2505, 2513, 2519, 2521, 2522, 2526, 2527, 2534] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk75, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk75_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2496_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2496 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2496_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2500_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2500 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2500_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2501_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2501 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2501_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2502_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2502 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2502_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2505_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2505 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2505_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2513_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2513 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2513_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2519_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2519 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2519_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2521_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2521 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2521_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2522_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2522 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2522_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2526_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2526 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2526_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2527_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2527 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2527_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row2534_sub : n41SharedS10A6L5StarR255J229T4Kind0Row2534 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row2534_sub
end ProofLab.Erdos1011N41
