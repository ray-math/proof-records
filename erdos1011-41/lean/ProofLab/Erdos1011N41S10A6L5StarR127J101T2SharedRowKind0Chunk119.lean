import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2482 : Erdos1011Row := ⟨[(67, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2483 : Erdos1011Row := ⟨[(68, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2484 : Erdos1011Row := ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2489 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2490 : Erdos1011Row := ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2491 : Erdos1011Row := ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2492 : Erdos1011Row := ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2493 : Erdos1011Row := ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2494 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2495 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2497 : Erdos1011Row := ⟨[(79, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2500 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk119 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2482,n41SharedS10A6L5StarR127J101T2Kind0Row2483,n41SharedS10A6L5StarR127J101T2Kind0Row2484,n41SharedS10A6L5StarR127J101T2Kind0Row2489,n41SharedS10A6L5StarR127J101T2Kind0Row2490,n41SharedS10A6L5StarR127J101T2Kind0Row2491,n41SharedS10A6L5StarR127J101T2Kind0Row2492,n41SharedS10A6L5StarR127J101T2Kind0Row2493,n41SharedS10A6L5StarR127J101T2Kind0Row2494,n41SharedS10A6L5StarR127J101T2Kind0Row2495,n41SharedS10A6L5StarR127J101T2Kind0Row2497,n41SharedS10A6L5StarR127J101T2Kind0Row2500]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk119_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk119 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2482, 2483, 2484, 2489, 2490, 2491, 2492, 2493, 2494, 2495, 2497, 2500] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk119, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk119_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2482_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2482 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2482_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2483_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2483 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2483_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2484_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2484 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2484_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2489_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2489 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2489_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2490_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2490 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2490_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2491_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2491 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2491_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2492_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2492 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2492_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2493_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2493 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2493_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2494_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2494 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2494_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2495_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2495 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2495_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2497_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2497 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2497_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2500_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2500 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk119_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2500_sub
end ProofLab.Erdos1011N41
