import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2390 : Erdos1011Row := ⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2391 : Erdos1011Row := ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2392 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2393 : Erdos1011Row := ⟨[(78, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2394 : Erdos1011Row := ⟨[(79, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2395 : Erdos1011Row := ⟨[(89, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2398 : Erdos1011Row := ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2400 : Erdos1011Row := ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2401 : Erdos1011Row := ⟨[(67, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2403 : Erdos1011Row := ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk75 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2390,n41SharedS10A6L5StarR127J101T4Kind0Row2391,n41SharedS10A6L5StarR127J101T4Kind0Row2392,n41SharedS10A6L5StarR127J101T4Kind0Row2393,n41SharedS10A6L5StarR127J101T4Kind0Row2394,n41SharedS10A6L5StarR127J101T4Kind0Row2395,n41SharedS10A6L5StarR127J101T4Kind0Row2398,n41SharedS10A6L5StarR127J101T4Kind0Row2399,n41SharedS10A6L5StarR127J101T4Kind0Row2400,n41SharedS10A6L5StarR127J101T4Kind0Row2401,n41SharedS10A6L5StarR127J101T4Kind0Row2402,n41SharedS10A6L5StarR127J101T4Kind0Row2403]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk75_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk75 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2390, 2391, 2392, 2393, 2394, 2395, 2398, 2399, 2400, 2401, 2402, 2403] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk75, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk75_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2390_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2390 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2390_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2391_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2391 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2391_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2392_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2392 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2392_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2393_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2393 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2393_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2394_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2394 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2394_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2395_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2395 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2395_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2398_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2398 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2398_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2399_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2399 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2399_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2400_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2400 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2400_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2401_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2401 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2401_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2402_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2402 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2402_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2403_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2403 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2403_sub
end ProofLab.Erdos1011N41
