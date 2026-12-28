import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2425 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2426 : Erdos1011Row := ⟨[(78, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2427 : Erdos1011Row := ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2428 : Erdos1011Row := ⟨[(89, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2432 : Erdos1011Row := ⟨[(7, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2436 : Erdos1011Row := ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2438 : Erdos1011Row := ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2439 : Erdos1011Row := ⟨[(67, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2440 : Erdos1011Row := ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk116 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2425,n41SharedS10A6L5StarR127J101T2Kind0Row2426,n41SharedS10A6L5StarR127J101T2Kind0Row2427,n41SharedS10A6L5StarR127J101T2Kind0Row2428,n41SharedS10A6L5StarR127J101T2Kind0Row2432,n41SharedS10A6L5StarR127J101T2Kind0Row2433,n41SharedS10A6L5StarR127J101T2Kind0Row2434,n41SharedS10A6L5StarR127J101T2Kind0Row2436,n41SharedS10A6L5StarR127J101T2Kind0Row2437,n41SharedS10A6L5StarR127J101T2Kind0Row2438,n41SharedS10A6L5StarR127J101T2Kind0Row2439,n41SharedS10A6L5StarR127J101T2Kind0Row2440]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk116_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk116 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2425, 2426, 2427, 2428, 2432, 2433, 2434, 2436, 2437, 2438, 2439, 2440] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk116, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk116_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2425_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2425 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2425_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2426_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2426 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2426_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2427_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2427 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2427_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2428_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2428 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2428_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2432_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2432 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2432_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2433_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2433_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2434_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2434 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2434_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2436_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2436 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2436_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2437_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2437_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2438_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2438 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2438_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2439_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2439 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2439_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2440_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2440 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk116_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2440_sub
end ProofLab.Erdos1011N41
