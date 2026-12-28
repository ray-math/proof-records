import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2589 : Erdos1011Row := ⟨[(27, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2590 : Erdos1011Row := ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2591 : Erdos1011Row := ⟨[(29, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2619 : Erdos1011Row := ⟨[(3, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2623 : Erdos1011Row := ⟨[(8, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2643 : Erdos1011Row := ⟨[(16, (1 : Int)), (1102, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2679 : Erdos1011Row := ⟨[(14, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2680 : Erdos1011Row := ⟨[(15, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2681 : Erdos1011Row := ⟨[(16, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2704 : Erdos1011Row := ⟨[(27, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2705 : Erdos1011Row := ⟨[(28, (1 : Int)), (1112, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2818 : Erdos1011Row := ⟨[(486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (998, (4 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-6 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row2589,n41SharedS10A7L5EdgeR127J101T3Kind0Row2590,n41SharedS10A7L5EdgeR127J101T3Kind0Row2591,n41SharedS10A7L5EdgeR127J101T3Kind0Row2619,n41SharedS10A7L5EdgeR127J101T3Kind0Row2623,n41SharedS10A7L5EdgeR127J101T3Kind0Row2643,n41SharedS10A7L5EdgeR127J101T3Kind0Row2679,n41SharedS10A7L5EdgeR127J101T3Kind0Row2680,n41SharedS10A7L5EdgeR127J101T3Kind0Row2681,n41SharedS10A7L5EdgeR127J101T3Kind0Row2704,n41SharedS10A7L5EdgeR127J101T3Kind0Row2705,n41SharedS10A7L5EdgeR127J101T3Kind0Row2818]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [2589, 2590, 2591, 2619, 2623, 2643, 2679, 2680, 2681, 2704, 2705, 2818] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2589_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2589 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2589_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2590_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2590 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2590_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2591_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2591 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2591_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2619_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2619 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2619_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2623_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2623 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2623_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2643_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2643 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2643_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2679_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2679 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2679_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2680_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2680 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2680_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2681_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2681 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2681_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2704_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2704 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2704_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2705_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2705 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2705_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2818_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2818 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2818_sub
end ProofLab.Erdos1011N41
