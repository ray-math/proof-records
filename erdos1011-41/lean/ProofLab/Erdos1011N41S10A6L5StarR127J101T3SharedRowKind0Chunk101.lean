import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2239 : Erdos1011Row := ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2240 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2241 : Erdos1011Row := ⟨[(47, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2242 : Erdos1011Row := ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2243 : Erdos1011Row := ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2248 : Erdos1011Row := ⟨[(57, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2249 : Erdos1011Row := ⟨[(58, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2250 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2251 : Erdos1011Row := ⟨[(78, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2252 : Erdos1011Row := ⟨[(79, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2253 : Erdos1011Row := ⟨[(89, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2256 : Erdos1011Row := ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk101 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2239,n41SharedS10A6L5StarR127J101T3Kind0Row2240,n41SharedS10A6L5StarR127J101T3Kind0Row2241,n41SharedS10A6L5StarR127J101T3Kind0Row2242,n41SharedS10A6L5StarR127J101T3Kind0Row2243,n41SharedS10A6L5StarR127J101T3Kind0Row2248,n41SharedS10A6L5StarR127J101T3Kind0Row2249,n41SharedS10A6L5StarR127J101T3Kind0Row2250,n41SharedS10A6L5StarR127J101T3Kind0Row2251,n41SharedS10A6L5StarR127J101T3Kind0Row2252,n41SharedS10A6L5StarR127J101T3Kind0Row2253,n41SharedS10A6L5StarR127J101T3Kind0Row2256]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk101_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk101 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2239, 2240, 2241, 2242, 2243, 2248, 2249, 2250, 2251, 2252, 2253, 2256] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk101, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk101_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2239_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2239 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2239_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2240_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2240 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2240_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2241_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2241 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2241_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2242_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2242 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2242_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2243_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2243 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2243_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2248_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2248 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2248_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2249_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2249 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2249_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2250_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2250 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2250_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2251_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2251 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2251_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2252_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2252 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2252_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2253_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2253 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2253_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2256_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2256 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2256_sub
end ProofLab.Erdos1011N41
