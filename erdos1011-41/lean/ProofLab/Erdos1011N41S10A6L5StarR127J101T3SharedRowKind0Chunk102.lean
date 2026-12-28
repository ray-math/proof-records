import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2257 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2258 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2259 : Erdos1011Row := ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2260 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2261 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2262 : Erdos1011Row := ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2266 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2270 : Erdos1011Row := ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2271 : Erdos1011Row := ⟨[(58, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2272 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2278 : Erdos1011Row := ⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2279 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk102 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2257,n41SharedS10A6L5StarR127J101T3Kind0Row2258,n41SharedS10A6L5StarR127J101T3Kind0Row2259,n41SharedS10A6L5StarR127J101T3Kind0Row2260,n41SharedS10A6L5StarR127J101T3Kind0Row2261,n41SharedS10A6L5StarR127J101T3Kind0Row2262,n41SharedS10A6L5StarR127J101T3Kind0Row2266,n41SharedS10A6L5StarR127J101T3Kind0Row2270,n41SharedS10A6L5StarR127J101T3Kind0Row2271,n41SharedS10A6L5StarR127J101T3Kind0Row2272,n41SharedS10A6L5StarR127J101T3Kind0Row2278,n41SharedS10A6L5StarR127J101T3Kind0Row2279]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk102_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk102 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2257, 2258, 2259, 2260, 2261, 2262, 2266, 2270, 2271, 2272, 2278, 2279] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk102, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk102_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2257_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2257 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2257_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2258_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2258 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2258_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2259_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2259_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2260_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2260 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2260_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2261_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2261 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2261_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2262_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2262_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2266_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2266_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2270_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2270 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2270_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2271_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2271 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2271_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2272_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2272_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2278_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2278 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2278_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2279_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2279 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk102_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2279_sub
end ProofLab.Erdos1011N41
