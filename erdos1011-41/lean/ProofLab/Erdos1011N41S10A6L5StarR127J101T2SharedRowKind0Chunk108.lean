import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2266 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2270 : Erdos1011Row := ⟨[(57, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2271 : Erdos1011Row := ⟨[(58, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2272 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2278 : Erdos1011Row := ⟨[(27, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2279 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2280 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2281 : Erdos1011Row := ⟨[(57, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2282 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2283 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2284 : Erdos1011Row := ⟨[(78, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2285 : Erdos1011Row := ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk108 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2266,n41SharedS10A6L5StarR127J101T2Kind0Row2270,n41SharedS10A6L5StarR127J101T2Kind0Row2271,n41SharedS10A6L5StarR127J101T2Kind0Row2272,n41SharedS10A6L5StarR127J101T2Kind0Row2278,n41SharedS10A6L5StarR127J101T2Kind0Row2279,n41SharedS10A6L5StarR127J101T2Kind0Row2280,n41SharedS10A6L5StarR127J101T2Kind0Row2281,n41SharedS10A6L5StarR127J101T2Kind0Row2282,n41SharedS10A6L5StarR127J101T2Kind0Row2283,n41SharedS10A6L5StarR127J101T2Kind0Row2284,n41SharedS10A6L5StarR127J101T2Kind0Row2285]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk108_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk108 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2266, 2270, 2271, 2272, 2278, 2279, 2280, 2281, 2282, 2283, 2284, 2285] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk108, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk108_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2266_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2266_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2270_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2270 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2270_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2271_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2271 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2271_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2272_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2272_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2278_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2278 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2278_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2279_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2279 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2279_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2280_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2280 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2280_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2281_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2281 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2281_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2282_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2282 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2282_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2283_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2283 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2283_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2284_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2284_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2285_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2285 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2285_sub
end ProofLab.Erdos1011N41
