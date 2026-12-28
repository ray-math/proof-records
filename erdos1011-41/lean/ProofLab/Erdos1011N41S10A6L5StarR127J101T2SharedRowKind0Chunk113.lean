import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2366 : Erdos1011Row := ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2367 : Erdos1011Row := ⟨[(57, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2368 : Erdos1011Row := ⟨[(58, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2369 : Erdos1011Row := ⟨[(59, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2376 : Erdos1011Row := ⟨[(27, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2377 : Erdos1011Row := ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2378 : Erdos1011Row := ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2379 : Erdos1011Row := ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2380 : Erdos1011Row := ⟨[(47, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2381 : Erdos1011Row := ⟨[(48, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2382 : Erdos1011Row := ⟨[(49, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2383 : Erdos1011Row := ⟨[(57, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk113 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2366,n41SharedS10A6L5StarR127J101T2Kind0Row2367,n41SharedS10A6L5StarR127J101T2Kind0Row2368,n41SharedS10A6L5StarR127J101T2Kind0Row2369,n41SharedS10A6L5StarR127J101T2Kind0Row2376,n41SharedS10A6L5StarR127J101T2Kind0Row2377,n41SharedS10A6L5StarR127J101T2Kind0Row2378,n41SharedS10A6L5StarR127J101T2Kind0Row2379,n41SharedS10A6L5StarR127J101T2Kind0Row2380,n41SharedS10A6L5StarR127J101T2Kind0Row2381,n41SharedS10A6L5StarR127J101T2Kind0Row2382,n41SharedS10A6L5StarR127J101T2Kind0Row2383]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk113_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk113 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2366, 2367, 2368, 2369, 2376, 2377, 2378, 2379, 2380, 2381, 2382, 2383] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk113, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk113_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2366_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2366 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2366_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2367_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2367 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2367_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2368_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2368 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2368_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2369_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2369 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2369_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2376_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2376 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2376_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2377_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2377 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2377_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2378_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2378 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2378_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2379_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2379 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2379_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2380_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2380 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2380_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2381_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2381 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2381_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2382_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2382 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2382_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2383_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2383 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk113_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2383_sub
end ProofLab.Erdos1011N41
