import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2395 : Erdos1011Row := ⟨[(89, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2398 : Erdos1011Row := ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2400 : Erdos1011Row := ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2401 : Erdos1011Row := ⟨[(67, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2403 : Erdos1011Row := ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2404 : Erdos1011Row := ⟨[(78, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2412 : Erdos1011Row := ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2413 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2414 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk108 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2395,n41SharedS10A6L5StarR127J101T3Kind0Row2398,n41SharedS10A6L5StarR127J101T3Kind0Row2399,n41SharedS10A6L5StarR127J101T3Kind0Row2400,n41SharedS10A6L5StarR127J101T3Kind0Row2401,n41SharedS10A6L5StarR127J101T3Kind0Row2402,n41SharedS10A6L5StarR127J101T3Kind0Row2403,n41SharedS10A6L5StarR127J101T3Kind0Row2404,n41SharedS10A6L5StarR127J101T3Kind0Row2408,n41SharedS10A6L5StarR127J101T3Kind0Row2412,n41SharedS10A6L5StarR127J101T3Kind0Row2413,n41SharedS10A6L5StarR127J101T3Kind0Row2414]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk108_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk108 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2395, 2398, 2399, 2400, 2401, 2402, 2403, 2404, 2408, 2412, 2413, 2414] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk108, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk108_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2395_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2395 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2395_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2398_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2398 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2398_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2399_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2399 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2399_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2400_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2400 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2400_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2401_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2401 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2401_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2402_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2402 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2402_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2403_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2403 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2403_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2404_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2404 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2404_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2408_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2408 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2408_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2412_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2412 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2412_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2413_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2413 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2413_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2414_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2414 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk108_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2414_sub
end ProofLab.Erdos1011N41
