import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row128 : Erdos1011Row := ⟨[(78, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row129 : Erdos1011Row := ⟨[(79, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row130 : Erdos1011Row := ⟨[(89, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row160 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row162 : Erdos1011Row := ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row165 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row170 : Erdos1011Row := ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row171 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row191 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row193 : Erdos1011Row := ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row196 : Erdos1011Row := ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row201 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row128,n41SharedS10A7L5EdgeR127J101T3Kind0Row129,n41SharedS10A7L5EdgeR127J101T3Kind0Row130,n41SharedS10A7L5EdgeR127J101T3Kind0Row160,n41SharedS10A7L5EdgeR127J101T3Kind0Row162,n41SharedS10A7L5EdgeR127J101T3Kind0Row165,n41SharedS10A7L5EdgeR127J101T3Kind0Row170,n41SharedS10A7L5EdgeR127J101T3Kind0Row171,n41SharedS10A7L5EdgeR127J101T3Kind0Row191,n41SharedS10A7L5EdgeR127J101T3Kind0Row193,n41SharedS10A7L5EdgeR127J101T3Kind0Row196,n41SharedS10A7L5EdgeR127J101T3Kind0Row201]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [128, 129, 130, 160, 162, 165, 170, 171, 191, 193, 196, 201] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row128_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row128 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row128_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row129_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row129 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row129_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row130_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row130 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row130_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row160_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row160 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row160_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row162_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row162 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row162_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row165_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row165 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row165_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row170_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row170 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row170_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row171_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row171 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row171_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row191_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row191 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row191_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row193_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row193 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row193_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row196_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row196 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row196_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row201_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row201 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk2_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row201_sub
end ProofLab.Erdos1011N41
