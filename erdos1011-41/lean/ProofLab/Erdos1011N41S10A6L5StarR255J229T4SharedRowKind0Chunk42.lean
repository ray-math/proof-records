import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1424 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1426 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1428 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1433 : Erdos1011Row := ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1435 : Erdos1011Row := ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1443 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1446 : Erdos1011Row := ⟨[(79, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1448 : Erdos1011Row := ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1449 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1457 : Erdos1011Row := ⟨[(29, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1459 : Erdos1011Row := ⟨[(59, (1 : Int)), (776, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1465 : Erdos1011Row := ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1424,n41SharedS10A6L5StarR255J229T4Kind0Row1426,n41SharedS10A6L5StarR255J229T4Kind0Row1428,n41SharedS10A6L5StarR255J229T4Kind0Row1433,n41SharedS10A6L5StarR255J229T4Kind0Row1435,n41SharedS10A6L5StarR255J229T4Kind0Row1443,n41SharedS10A6L5StarR255J229T4Kind0Row1446,n41SharedS10A6L5StarR255J229T4Kind0Row1448,n41SharedS10A6L5StarR255J229T4Kind0Row1449,n41SharedS10A6L5StarR255J229T4Kind0Row1457,n41SharedS10A6L5StarR255J229T4Kind0Row1459,n41SharedS10A6L5StarR255J229T4Kind0Row1465]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk42_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1424, 1426, 1428, 1433, 1435, 1443, 1446, 1448, 1449, 1457, 1459, 1465] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk42, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1424_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1424 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1424_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1426_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1426 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1426_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1428_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1428 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1428_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1433_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1433 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1433_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1435_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1435 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1435_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1443_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1443 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1443_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1446_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1446 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1446_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1448_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1448 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1448_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1449_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1449 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1449_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1457_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1457 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1457_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1459_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1459 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1459_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1465_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1465 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1465_sub
end ProofLab.Erdos1011N41
