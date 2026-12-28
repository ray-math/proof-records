import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row2296 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2297 : Erdos1011Row := ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2298 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2300 : Erdos1011Row := ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2301 : Erdos1011Row := ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2302 : Erdos1011Row := ⟨[(89, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2397 : Erdos1011Row := ⟨[(6, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2398 : Erdos1011Row := ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2409 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk19 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row2296,n41SharedS10A6L5StarR63J37T2Kind0Row2297,n41SharedS10A6L5StarR63J37T2Kind0Row2298,n41SharedS10A6L5StarR63J37T2Kind0Row2299,n41SharedS10A6L5StarR63J37T2Kind0Row2300,n41SharedS10A6L5StarR63J37T2Kind0Row2301,n41SharedS10A6L5StarR63J37T2Kind0Row2302,n41SharedS10A6L5StarR63J37T2Kind0Row2397,n41SharedS10A6L5StarR63J37T2Kind0Row2398,n41SharedS10A6L5StarR63J37T2Kind0Row2399,n41SharedS10A6L5StarR63J37T2Kind0Row2408,n41SharedS10A6L5StarR63J37T2Kind0Row2409]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk19_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [2296, 2297, 2298, 2299, 2300, 2301, 2302, 2397, 2398, 2399, 2408, 2409] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk19, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2296_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2296 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2296_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2297_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2297 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2297_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2298_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2298 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2298_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2299_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2299 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2299_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2300_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2300 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2300_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2301_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2301 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2301_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2302_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2302 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2302_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2397_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2397 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2397_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2398_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2398 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2398_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2399_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2399 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2399_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2408_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2408 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2408_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2409_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2409 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2409_sub
end ProofLab.Erdos1011N41
