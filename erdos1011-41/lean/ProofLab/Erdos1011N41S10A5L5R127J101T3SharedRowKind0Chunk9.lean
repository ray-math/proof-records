import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row245 : Erdos1011Row := ⟨[(6, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row246 : Erdos1011Row := ⟨[(25, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row247 : Erdos1011Row := ⟨[(26, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row248 : Erdos1011Row := ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row250 : Erdos1011Row := ⟨[(35, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row251 : Erdos1011Row := ⟨[(36, (1 : Int)), (204, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row254 : Erdos1011Row := ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row257 : Erdos1011Row := ⟨[(35, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row258 : Erdos1011Row := ⟨[(36, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row262 : Erdos1011Row := ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row263 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row264 : Erdos1011Row := ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row245,n41SharedS10A5L5R127J101T3Kind0Row246,n41SharedS10A5L5R127J101T3Kind0Row247,n41SharedS10A5L5R127J101T3Kind0Row248,n41SharedS10A5L5R127J101T3Kind0Row250,n41SharedS10A5L5R127J101T3Kind0Row251,n41SharedS10A5L5R127J101T3Kind0Row254,n41SharedS10A5L5R127J101T3Kind0Row257,n41SharedS10A5L5R127J101T3Kind0Row258,n41SharedS10A5L5R127J101T3Kind0Row262,n41SharedS10A5L5R127J101T3Kind0Row263,n41SharedS10A5L5R127J101T3Kind0Row264]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk9_eq : n41SharedS10A5L5R127J101T3Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [245, 246, 247, 248, 250, 251, 254, 257, 258, 262, 263, 264] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk9, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row245_sub : n41SharedS10A5L5R127J101T3Kind0Row245 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row245_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row246_sub : n41SharedS10A5L5R127J101T3Kind0Row246 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row246_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row247_sub : n41SharedS10A5L5R127J101T3Kind0Row247 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row247_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row248_sub : n41SharedS10A5L5R127J101T3Kind0Row248 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row248_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row250_sub : n41SharedS10A5L5R127J101T3Kind0Row250 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row250_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row251_sub : n41SharedS10A5L5R127J101T3Kind0Row251 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row251_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row254_sub : n41SharedS10A5L5R127J101T3Kind0Row254 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row254_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row257_sub : n41SharedS10A5L5R127J101T3Kind0Row257 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row257_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row258_sub : n41SharedS10A5L5R127J101T3Kind0Row258 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row258_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row262_sub : n41SharedS10A5L5R127J101T3Kind0Row262 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row262_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row263_sub : n41SharedS10A5L5R127J101T3Kind0Row263 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row263_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row264_sub : n41SharedS10A5L5R127J101T3Kind0Row264 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row264_sub
end ProofLab.Erdos1011N41
