import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR63J37T2Kind0Row2193 : Erdos1011Row := ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2194 : Erdos1011Row := ⟨[(79, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2195 : Erdos1011Row := ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2219 : Erdos1011Row := ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2220 : Erdos1011Row := ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2221 : Erdos1011Row := ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2222 : Erdos1011Row := ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2223 : Erdos1011Row := ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2224 : Erdos1011Row := ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2256 : Erdos1011Row := ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2257 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR63J37T2Kind0Row2258 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR63J37T2Kind0Chunk17 : List Erdos1011Row := [n41SharedS10A6L5StarR63J37T2Kind0Row2193,n41SharedS10A6L5StarR63J37T2Kind0Row2194,n41SharedS10A6L5StarR63J37T2Kind0Row2195,n41SharedS10A6L5StarR63J37T2Kind0Row2219,n41SharedS10A6L5StarR63J37T2Kind0Row2220,n41SharedS10A6L5StarR63J37T2Kind0Row2221,n41SharedS10A6L5StarR63J37T2Kind0Row2222,n41SharedS10A6L5StarR63J37T2Kind0Row2223,n41SharedS10A6L5StarR63J37T2Kind0Row2224,n41SharedS10A6L5StarR63J37T2Kind0Row2256,n41SharedS10A6L5StarR63J37T2Kind0Row2257,n41SharedS10A6L5StarR63J37T2Kind0Row2258]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk17_eq : n41SharedS10A6L5StarR63J37T2Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 63 37 2) [2193, 2194, 2195, 2219, 2220, 2221, 2222, 2223, 2224, 2256, 2257, 2258] := by
  decide +kernel
theorem n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub : ∀ r ∈ n41SharedS10A6L5StarR63J37T2Kind0Chunk17, r ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR63J37T2Kind0Chunk17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2193_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2193 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2193_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2194_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2194 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2194_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2195_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2195 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2195_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2219_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2219 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2219_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2220_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2220 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2220_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2221_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2221 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2221_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2222_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2222 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2222_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2223_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2223 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2223_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2224_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2224 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2224_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2256_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2256 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2256_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2257_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2257 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2257_sub
theorem n41SharedS10A6L5StarR63J37T2Kind0Row2258_sub : n41SharedS10A6L5StarR63J37T2Kind0Row2258 ∈ erdos1011LPRows 10 5 6 71 19 2 63 37 2 := by
  apply n41SharedS10A6L5StarR63J37T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR63J37T2Kind0Row2258_sub
end ProofLab.Erdos1011N41
