import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row2495 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2496 : Erdos1011Row := ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2497 : Erdos1011Row := ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2498 : Erdos1011Row := ⟨[(89, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2532 : Erdos1011Row := ⟨[(56, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2534 : Erdos1011Row := ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2535 : Erdos1011Row := ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2544 : Erdos1011Row := ⟨[(6, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2545 : Erdos1011Row := ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2546 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2547 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2548 : Erdos1011Row := ⟨[(56, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row2495,n41SharedS10A6L5StarR63J37T2Kind0Row2496,n41SharedS10A6L5StarR63J37T2Kind0Row2497,n41SharedS10A6L5StarR63J37T2Kind0Row2498,n41SharedS10A6L5StarR63J37T2Kind0Row2532,n41SharedS10A6L5StarR63J37T2Kind0Row2534,n41SharedS10A6L5StarR63J37T2Kind0Row2535,n41SharedS10A6L5StarR63J37T2Kind0Row2544,n41SharedS10A6L5StarR63J37T2Kind0Row2545,n41SharedS10A6L5StarR63J37T2Kind0Row2546,n41SharedS10A6L5StarR63J37T2Kind0Row2547,n41SharedS10A6L5StarR63J37T2Kind0Row2548]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk23_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [2495, 2496, 2497, 2498, 2532, 2534, 2535, 2544, 2545, 2546, 2547, 2548] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk23, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2495_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2495 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2495_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2496_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2496 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2496_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2497_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2497 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2497_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2498_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2498 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2498_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2532_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2532 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2532_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2534_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2534 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2534_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2535_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2535 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2535_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2544_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2544 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2544_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2545_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2545 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2545_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2546_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2546 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2546_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2547_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2547 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2547_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2548_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2548 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2548_sub
end ProofLab.Erdos1011N41
