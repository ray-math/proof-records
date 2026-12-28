import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2280 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2281 : Erdos1011Row := ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2282 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2283 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2284 : Erdos1011Row := ⟨[(78, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2290 : Erdos1011Row := ⟨[(7, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2291 : Erdos1011Row := ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2292 : Erdos1011Row := ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2294 : Erdos1011Row := ⟨[(27, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2295 : Erdos1011Row := ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2296 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2297 : Erdos1011Row := ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk103 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2280,n41SharedS10A6L5StarR127J101T3Kind0Row2281,n41SharedS10A6L5StarR127J101T3Kind0Row2282,n41SharedS10A6L5StarR127J101T3Kind0Row2283,n41SharedS10A6L5StarR127J101T3Kind0Row2284,n41SharedS10A6L5StarR127J101T3Kind0Row2290,n41SharedS10A6L5StarR127J101T3Kind0Row2291,n41SharedS10A6L5StarR127J101T3Kind0Row2292,n41SharedS10A6L5StarR127J101T3Kind0Row2294,n41SharedS10A6L5StarR127J101T3Kind0Row2295,n41SharedS10A6L5StarR127J101T3Kind0Row2296,n41SharedS10A6L5StarR127J101T3Kind0Row2297]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk103_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk103 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2280, 2281, 2282, 2283, 2284, 2290, 2291, 2292, 2294, 2295, 2296, 2297] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk103, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk103_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2280_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2280 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2280_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2281_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2281 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2281_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2282_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2282 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2282_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2283_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2283 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2283_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2284_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2284_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2290_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2290 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2290_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2291_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2291 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2291_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2292_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2292 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2292_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2294_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2294 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2294_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2295_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2295 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2295_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2296_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2296 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2296_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2297_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2297 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk103_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2297_sub
end ProofLab.Erdos1011N41
