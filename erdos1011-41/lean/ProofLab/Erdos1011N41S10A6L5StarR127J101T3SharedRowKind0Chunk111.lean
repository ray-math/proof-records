import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2461 : Erdos1011Row := ⟨[(9, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2462 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2466 : Erdos1011Row := ⟨[(67, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2468 : Erdos1011Row := ⟨[(69, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2474 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2478 : Erdos1011Row := ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2482 : Erdos1011Row := ⟨[(67, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2483 : Erdos1011Row := ⟨[(68, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2484 : Erdos1011Row := ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2489 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2492 : Erdos1011Row := ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2493 : Erdos1011Row := ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk111 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2461,n41SharedS10A6L5StarR127J101T3Kind0Row2462,n41SharedS10A6L5StarR127J101T3Kind0Row2466,n41SharedS10A6L5StarR127J101T3Kind0Row2468,n41SharedS10A6L5StarR127J101T3Kind0Row2474,n41SharedS10A6L5StarR127J101T3Kind0Row2478,n41SharedS10A6L5StarR127J101T3Kind0Row2482,n41SharedS10A6L5StarR127J101T3Kind0Row2483,n41SharedS10A6L5StarR127J101T3Kind0Row2484,n41SharedS10A6L5StarR127J101T3Kind0Row2489,n41SharedS10A6L5StarR127J101T3Kind0Row2492,n41SharedS10A6L5StarR127J101T3Kind0Row2493]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk111_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk111 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2461, 2462, 2466, 2468, 2474, 2478, 2482, 2483, 2484, 2489, 2492, 2493] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk111, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk111_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2461_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2461 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2461_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2462_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2462 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2462_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2466_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2466 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2466_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2468_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2468 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2468_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2474_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2474 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2474_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2478_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2478 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2478_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2482_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2482 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2482_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2483_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2483 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2483_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2484_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2484 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2484_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2489_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2489 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2489_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2492_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2492 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2492_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2493_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2493 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk111_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2493_sub
end ProofLab.Erdos1011N41
