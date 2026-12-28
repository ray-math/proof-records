import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row263 : Erdos1011Row := ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row264 : Erdos1011Row := ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row265 : Erdos1011Row := ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row266 : Erdos1011Row := ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row272 : Erdos1011Row := ⟨[(45, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row273 : Erdos1011Row := ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row284 : Erdos1011Row := ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row285 : Erdos1011Row := ⟨[(27, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row289 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row290 : Erdos1011Row := ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row299 : Erdos1011Row := ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row300 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row263,n41SharedS10A6L5StarR127J101T3Kind0Row264,n41SharedS10A6L5StarR127J101T3Kind0Row265,n41SharedS10A6L5StarR127J101T3Kind0Row266,n41SharedS10A6L5StarR127J101T3Kind0Row272,n41SharedS10A6L5StarR127J101T3Kind0Row273,n41SharedS10A6L5StarR127J101T3Kind0Row284,n41SharedS10A6L5StarR127J101T3Kind0Row285,n41SharedS10A6L5StarR127J101T3Kind0Row289,n41SharedS10A6L5StarR127J101T3Kind0Row290,n41SharedS10A6L5StarR127J101T3Kind0Row299,n41SharedS10A6L5StarR127J101T3Kind0Row300]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk9_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [263, 264, 265, 266, 272, 273, 284, 285, 289, 290, 299, 300] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row263_sub : n41SharedS10A6L5StarR127J101T3Kind0Row263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row263_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row264_sub : n41SharedS10A6L5StarR127J101T3Kind0Row264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row264_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row265_sub : n41SharedS10A6L5StarR127J101T3Kind0Row265 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row265_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row266_sub : n41SharedS10A6L5StarR127J101T3Kind0Row266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row266_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row272_sub : n41SharedS10A6L5StarR127J101T3Kind0Row272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row272_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row273_sub : n41SharedS10A6L5StarR127J101T3Kind0Row273 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row273_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row284_sub : n41SharedS10A6L5StarR127J101T3Kind0Row284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row284_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row285_sub : n41SharedS10A6L5StarR127J101T3Kind0Row285 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row285_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row289_sub : n41SharedS10A6L5StarR127J101T3Kind0Row289 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row289_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row290_sub : n41SharedS10A6L5StarR127J101T3Kind0Row290 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row290_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row299_sub : n41SharedS10A6L5StarR127J101T3Kind0Row299 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row299_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row300_sub : n41SharedS10A6L5StarR127J101T3Kind0Row300 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row300_sub
end ProofLab.Erdos1011N41
