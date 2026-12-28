import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2593 : Erdos1011Row := ⟨[(37, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2595 : Erdos1011Row := ⟨[(39, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2597 : Erdos1011Row := ⟨[(57, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2598 : Erdos1011Row := ⟨[(58, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2599 : Erdos1011Row := ⟨[(59, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2600 : Erdos1011Row := ⟨[(67, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2601 : Erdos1011Row := ⟨[(68, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2602 : Erdos1011Row := ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2607 : Erdos1011Row := ⟨[(45, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2608 : Erdos1011Row := ⟨[(46, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2609 : Erdos1011Row := ⟨[(47, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2610 : Erdos1011Row := ⟨[(48, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk125 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2593,n41SharedS10A6L5StarR127J101T2Kind0Row2595,n41SharedS10A6L5StarR127J101T2Kind0Row2597,n41SharedS10A6L5StarR127J101T2Kind0Row2598,n41SharedS10A6L5StarR127J101T2Kind0Row2599,n41SharedS10A6L5StarR127J101T2Kind0Row2600,n41SharedS10A6L5StarR127J101T2Kind0Row2601,n41SharedS10A6L5StarR127J101T2Kind0Row2602,n41SharedS10A6L5StarR127J101T2Kind0Row2607,n41SharedS10A6L5StarR127J101T2Kind0Row2608,n41SharedS10A6L5StarR127J101T2Kind0Row2609,n41SharedS10A6L5StarR127J101T2Kind0Row2610]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk125_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk125 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2593, 2595, 2597, 2598, 2599, 2600, 2601, 2602, 2607, 2608, 2609, 2610] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk125, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk125_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2593_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2593 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2593_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2595_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2595 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2595_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2597_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2597 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2597_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2598_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2598 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2598_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2599_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2599 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2599_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2600_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2600 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2600_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2601_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2601 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2601_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2602_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2602 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2602_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2607_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2607 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2607_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2608_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2608 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2608_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2609_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2609 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2609_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2610_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2610 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk125_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2610_sub
end ProofLab.Erdos1011N41
