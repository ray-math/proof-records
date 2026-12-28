import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row23 : Erdos1011Row := ⟨[(4, (1 : Int)), (7, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row27 : Erdos1011Row := ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row30 : Erdos1011Row := ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row33 : Erdos1011Row := ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row34 : Erdos1011Row := ⟨[(7, (1 : Int)), (9, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row40 : Erdos1011Row := ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row41 : Erdos1011Row := ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row42 : Erdos1011Row := ⟨[(19, (1 : Int)), (29, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk1 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row23,n41SharedS10A5L5R253J101T3Kind0Row27,n41SharedS10A5L5R253J101T3Kind0Row30,n41SharedS10A5L5R253J101T3Kind0Row33,n41SharedS10A5L5R253J101T3Kind0Row34,n41SharedS10A5L5R253J101T3Kind0Row36,n41SharedS10A5L5R253J101T3Kind0Row38,n41SharedS10A5L5R253J101T3Kind0Row39,n41SharedS10A5L5R253J101T3Kind0Row40,n41SharedS10A5L5R253J101T3Kind0Row41,n41SharedS10A5L5R253J101T3Kind0Row42,n41SharedS10A5L5R253J101T3Kind0Row49]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk1_eq : n41SharedS10A5L5R253J101T3Kind0Chunk1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [23, 27, 30, 33, 34, 36, 38, 39, 40, 41, 42, 49] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk1_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row23_sub : n41SharedS10A5L5R253J101T3Kind0Row23 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row23_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row27_sub : n41SharedS10A5L5R253J101T3Kind0Row27 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row27_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row30_sub : n41SharedS10A5L5R253J101T3Kind0Row30 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row30_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row33_sub : n41SharedS10A5L5R253J101T3Kind0Row33 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row33_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row34_sub : n41SharedS10A5L5R253J101T3Kind0Row34 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row34_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row36_sub : n41SharedS10A5L5R253J101T3Kind0Row36 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row36_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row38_sub : n41SharedS10A5L5R253J101T3Kind0Row38 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row38_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row39_sub : n41SharedS10A5L5R253J101T3Kind0Row39 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row39_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row40_sub : n41SharedS10A5L5R253J101T3Kind0Row40 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row40_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row41_sub : n41SharedS10A5L5R253J101T3Kind0Row41 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row41_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row42_sub : n41SharedS10A5L5R253J101T3Kind0Row42 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row42_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row49_sub : n41SharedS10A5L5R253J101T3Kind0Row49 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row49_sub
end ProofLab.Erdos1011N41
