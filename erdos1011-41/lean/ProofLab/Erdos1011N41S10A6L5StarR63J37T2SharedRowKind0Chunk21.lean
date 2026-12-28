import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row2431 : Erdos1011Row := ⟨[(6, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2432 : Erdos1011Row := ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2435 : Erdos1011Row := ⟨[(26, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2436 : Erdos1011Row := ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2438 : Erdos1011Row := ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2446 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2447 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2448 : Erdos1011Row := ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2449 : Erdos1011Row := ⟨[(39, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row2431,n41SharedS10A6L5StarR63J37T2Kind0Row2432,n41SharedS10A6L5StarR63J37T2Kind0Row2433,n41SharedS10A6L5StarR63J37T2Kind0Row2434,n41SharedS10A6L5StarR63J37T2Kind0Row2435,n41SharedS10A6L5StarR63J37T2Kind0Row2436,n41SharedS10A6L5StarR63J37T2Kind0Row2437,n41SharedS10A6L5StarR63J37T2Kind0Row2438,n41SharedS10A6L5StarR63J37T2Kind0Row2446,n41SharedS10A6L5StarR63J37T2Kind0Row2447,n41SharedS10A6L5StarR63J37T2Kind0Row2448,n41SharedS10A6L5StarR63J37T2Kind0Row2449]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk21_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [2431, 2432, 2433, 2434, 2435, 2436, 2437, 2438, 2446, 2447, 2448, 2449] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk21, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2431_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2431 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2431_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2432_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2432 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2432_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2433_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2433_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2434_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2434 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2434_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2435_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2435 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2435_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2436_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2436 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2436_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2437_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2437_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2438_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2438 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2438_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2446_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2446 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2446_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2447_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2447 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2447_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2448_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2448 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2448_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2449_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2449 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2449_sub
end ProofLab.Erdos1011N41
