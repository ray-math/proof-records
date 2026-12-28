import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1468 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1470 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1471 : Erdos1011Row := ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1473 : Erdos1011Row := ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1474 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1478 : Erdos1011Row := ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1480 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1483 : Erdos1011Row := ⟨[(9, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1484 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1485 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1488 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1489 : Erdos1011Row := ⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk43 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1468,n41SharedS10A6L5StarR255J229T4Kind0Row1470,n41SharedS10A6L5StarR255J229T4Kind0Row1471,n41SharedS10A6L5StarR255J229T4Kind0Row1473,n41SharedS10A6L5StarR255J229T4Kind0Row1474,n41SharedS10A6L5StarR255J229T4Kind0Row1478,n41SharedS10A6L5StarR255J229T4Kind0Row1480,n41SharedS10A6L5StarR255J229T4Kind0Row1483,n41SharedS10A6L5StarR255J229T4Kind0Row1484,n41SharedS10A6L5StarR255J229T4Kind0Row1485,n41SharedS10A6L5StarR255J229T4Kind0Row1488,n41SharedS10A6L5StarR255J229T4Kind0Row1489]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk43_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1468, 1470, 1471, 1473, 1474, 1478, 1480, 1483, 1484, 1485, 1488, 1489] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk43, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk43_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1468_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1468 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1468_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1470_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1470 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1470_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1471_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1471 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1471_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1473_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1473 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1473_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1474_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1474 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1474_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1478_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1478 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1478_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1480_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1480 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1480_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1483_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1483 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1483_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1484_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1484 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1484_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1485_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1485 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1485_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1488_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1488 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1488_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1489_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1489 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1489_sub
end ProofLab.Erdos1011N41
