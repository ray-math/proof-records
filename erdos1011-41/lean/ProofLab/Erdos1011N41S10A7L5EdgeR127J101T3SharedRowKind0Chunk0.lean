import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row2 : Erdos1011Row := ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row4 : Erdos1011Row := ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row37 : Erdos1011Row := ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row43 : Erdos1011Row := ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row49 : Erdos1011Row := ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row0,n41SharedS10A7L5EdgeR127J101T3Kind0Row2,n41SharedS10A7L5EdgeR127J101T3Kind0Row3,n41SharedS10A7L5EdgeR127J101T3Kind0Row4,n41SharedS10A7L5EdgeR127J101T3Kind0Row8,n41SharedS10A7L5EdgeR127J101T3Kind0Row15,n41SharedS10A7L5EdgeR127J101T3Kind0Row36,n41SharedS10A7L5EdgeR127J101T3Kind0Row37,n41SharedS10A7L5EdgeR127J101T3Kind0Row38,n41SharedS10A7L5EdgeR127J101T3Kind0Row39,n41SharedS10A7L5EdgeR127J101T3Kind0Row43,n41SharedS10A7L5EdgeR127J101T3Kind0Row49]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [0, 2, 3, 4, 8, 15, 36, 37, 38, 39, 43, 49] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row0_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row0 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row0_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row2_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row2 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row2_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row3_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row3 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row3_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row4_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row4 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row4_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row8_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row8 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row8_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row15_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row15 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row15_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row36_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row36 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row36_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row37_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row37 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row37_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row38_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row38 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row38_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row39_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row39 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row39_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row43_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row43 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row43_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row49_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row49 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row49_sub
end ProofLab.Erdos1011N41
