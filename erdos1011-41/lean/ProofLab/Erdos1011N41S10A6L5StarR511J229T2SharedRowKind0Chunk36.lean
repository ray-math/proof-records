import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1468 : Erdos1011Row := ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1470 : Erdos1011Row := ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1473 : Erdos1011Row := ⟨[(35, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1474 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1480 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1484 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1485 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1492 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1493 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1495 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1496 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1502 : Erdos1011Row := ⟨[(45, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk36 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1468,n41SharedS10A6L5StarR511J229T2Kind0Row1470,n41SharedS10A6L5StarR511J229T2Kind0Row1473,n41SharedS10A6L5StarR511J229T2Kind0Row1474,n41SharedS10A6L5StarR511J229T2Kind0Row1480,n41SharedS10A6L5StarR511J229T2Kind0Row1484,n41SharedS10A6L5StarR511J229T2Kind0Row1485,n41SharedS10A6L5StarR511J229T2Kind0Row1492,n41SharedS10A6L5StarR511J229T2Kind0Row1493,n41SharedS10A6L5StarR511J229T2Kind0Row1495,n41SharedS10A6L5StarR511J229T2Kind0Row1496,n41SharedS10A6L5StarR511J229T2Kind0Row1502]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk36_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1468, 1470, 1473, 1474, 1480, 1484, 1485, 1492, 1493, 1495, 1496, 1502] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk36, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk36_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1468_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1468 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1468_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1470_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1470 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1470_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1473_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1473 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1473_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1474_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1474 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1474_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1480_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1480 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1480_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1484_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1484 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1484_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1485_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1485 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1485_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1492_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1492 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1492_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1493_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1493 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1493_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1495_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1495 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1495_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1496_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1496 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1496_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1502_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1502 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1502_sub
end ProofLab.Erdos1011N41
