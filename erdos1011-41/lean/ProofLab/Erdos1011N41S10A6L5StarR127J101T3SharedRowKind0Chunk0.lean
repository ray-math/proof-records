import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1 : Erdos1011Row := ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2 : Erdos1011Row := ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row4 : Erdos1011Row := ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row5 : Erdos1011Row := ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row6 : Erdos1011Row := ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row7 : Erdos1011Row := ⟨[(9, (1 : Int)), (19, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row18 : Erdos1011Row := ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row19 : Erdos1011Row := ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk0 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row0,n41SharedS10A6L5StarR127J101T3Kind0Row1,n41SharedS10A6L5StarR127J101T3Kind0Row2,n41SharedS10A6L5StarR127J101T3Kind0Row3,n41SharedS10A6L5StarR127J101T3Kind0Row4,n41SharedS10A6L5StarR127J101T3Kind0Row5,n41SharedS10A6L5StarR127J101T3Kind0Row6,n41SharedS10A6L5StarR127J101T3Kind0Row7,n41SharedS10A6L5StarR127J101T3Kind0Row8,n41SharedS10A6L5StarR127J101T3Kind0Row15,n41SharedS10A6L5StarR127J101T3Kind0Row18,n41SharedS10A6L5StarR127J101T3Kind0Row19]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk0_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 18, 19] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk0, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row0_sub : n41SharedS10A6L5StarR127J101T3Kind0Row0 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row0_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row3_sub : n41SharedS10A6L5StarR127J101T3Kind0Row3 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row3_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row4_sub : n41SharedS10A6L5StarR127J101T3Kind0Row4 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row4_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row5_sub : n41SharedS10A6L5StarR127J101T3Kind0Row5 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row5_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row6_sub : n41SharedS10A6L5StarR127J101T3Kind0Row6 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row6_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row7_sub : n41SharedS10A6L5StarR127J101T3Kind0Row7 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row7_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row8_sub : n41SharedS10A6L5StarR127J101T3Kind0Row8 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row8_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row15_sub : n41SharedS10A6L5StarR127J101T3Kind0Row15 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row15_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row18_sub : n41SharedS10A6L5StarR127J101T3Kind0Row18 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row18_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row19_sub : n41SharedS10A6L5StarR127J101T3Kind0Row19 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row19_sub
end ProofLab.Erdos1011N41
