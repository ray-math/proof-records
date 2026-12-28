import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2348 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2349 : Erdos1011Row := ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2350 : Erdos1011Row := ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2351 : Erdos1011Row := ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2352 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2353 : Erdos1011Row := ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2358 : Erdos1011Row := ⟨[(14, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2363 : Erdos1011Row := ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2364 : Erdos1011Row := ⟨[(47, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2365 : Erdos1011Row := ⟨[(48, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk112 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2347,n41SharedS10A6L5StarR127J101T2Kind0Row2348,n41SharedS10A6L5StarR127J101T2Kind0Row2349,n41SharedS10A6L5StarR127J101T2Kind0Row2350,n41SharedS10A6L5StarR127J101T2Kind0Row2351,n41SharedS10A6L5StarR127J101T2Kind0Row2352,n41SharedS10A6L5StarR127J101T2Kind0Row2353,n41SharedS10A6L5StarR127J101T2Kind0Row2358,n41SharedS10A6L5StarR127J101T2Kind0Row2359,n41SharedS10A6L5StarR127J101T2Kind0Row2363,n41SharedS10A6L5StarR127J101T2Kind0Row2364,n41SharedS10A6L5StarR127J101T2Kind0Row2365]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk112_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk112 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2347, 2348, 2349, 2350, 2351, 2352, 2353, 2358, 2359, 2363, 2364, 2365] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk112, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk112_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2347_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2347 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2347_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2348_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2348 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2348_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2349_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2349 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2349_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2350_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2350 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2350_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2351_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2351 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2351_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2352_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2352 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2352_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2353_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2353 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2353_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2358_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2358 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2358_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2359_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2359 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2359_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2363_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2363 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2363_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2364_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2364 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2364_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2365_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2365 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk112_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2365_sub
end ProofLab.Erdos1011N41
