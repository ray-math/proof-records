import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row18 : Erdos1011Row := ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row19 : Erdos1011Row := ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row20 : Erdos1011Row := ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row28 : Erdos1011Row := ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row30 : Erdos1011Row := ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row33 : Erdos1011Row := ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row34 : Erdos1011Row := ⟨[(7, (1 : Int)), (9, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row35 : Erdos1011Row := ⟨[(8, (1 : Int)), (9, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row37 : Erdos1011Row := ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk1 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row15,n41SharedS10A5L5R127J101T3Kind0Row18,n41SharedS10A5L5R127J101T3Kind0Row19,n41SharedS10A5L5R127J101T3Kind0Row20,n41SharedS10A5L5R127J101T3Kind0Row28,n41SharedS10A5L5R127J101T3Kind0Row30,n41SharedS10A5L5R127J101T3Kind0Row33,n41SharedS10A5L5R127J101T3Kind0Row34,n41SharedS10A5L5R127J101T3Kind0Row35,n41SharedS10A5L5R127J101T3Kind0Row36,n41SharedS10A5L5R127J101T3Kind0Row37,n41SharedS10A5L5R127J101T3Kind0Row38]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk1_eq : n41SharedS10A5L5R127J101T3Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [15, 18, 19, 20, 28, 30, 33, 34, 35, 36, 37, 38] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk1_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk1, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row15_sub : n41SharedS10A5L5R127J101T3Kind0Row15 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row15_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row18_sub : n41SharedS10A5L5R127J101T3Kind0Row18 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row18_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row19_sub : n41SharedS10A5L5R127J101T3Kind0Row19 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row19_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row20_sub : n41SharedS10A5L5R127J101T3Kind0Row20 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row20_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row28_sub : n41SharedS10A5L5R127J101T3Kind0Row28 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row28_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row30_sub : n41SharedS10A5L5R127J101T3Kind0Row30 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row30_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row33_sub : n41SharedS10A5L5R127J101T3Kind0Row33 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row33_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row34_sub : n41SharedS10A5L5R127J101T3Kind0Row34 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row34_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row35_sub : n41SharedS10A5L5R127J101T3Kind0Row35 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row35_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row36_sub : n41SharedS10A5L5R127J101T3Kind0Row36 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row36_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row37_sub : n41SharedS10A5L5R127J101T3Kind0Row37 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row37_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row38_sub : n41SharedS10A5L5R127J101T3Kind0Row38 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row38_sub
end ProofLab.Erdos1011N41
