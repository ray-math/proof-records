import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2438 : Erdos1011Row := ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2439 : Erdos1011Row := ⟨[(67, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2440 : Erdos1011Row := ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2441 : Erdos1011Row := ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2443 : Erdos1011Row := ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2446 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2452 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2457 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2461 : Erdos1011Row := ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2462 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2466 : Erdos1011Row := ⟨[(67, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk77 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2437,n41SharedS10A6L5StarR127J101T4Kind0Row2438,n41SharedS10A6L5StarR127J101T4Kind0Row2439,n41SharedS10A6L5StarR127J101T4Kind0Row2440,n41SharedS10A6L5StarR127J101T4Kind0Row2441,n41SharedS10A6L5StarR127J101T4Kind0Row2443,n41SharedS10A6L5StarR127J101T4Kind0Row2446,n41SharedS10A6L5StarR127J101T4Kind0Row2452,n41SharedS10A6L5StarR127J101T4Kind0Row2457,n41SharedS10A6L5StarR127J101T4Kind0Row2461,n41SharedS10A6L5StarR127J101T4Kind0Row2462,n41SharedS10A6L5StarR127J101T4Kind0Row2466]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk77_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2437, 2438, 2439, 2440, 2441, 2443, 2446, 2452, 2457, 2461, 2462, 2466] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk77, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk77_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2437_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2437_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2438_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2438 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2438_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2439_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2439 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2439_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2440_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2440 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2440_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2441_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2441 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2441_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2443_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2443 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2443_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2446_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2446 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2446_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2452_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2452 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2452_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2457_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2457 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2457_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2461_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2461 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2461_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2462_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2462 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2462_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2466_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2466 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2466_sub
end ProofLab.Erdos1011N41
