import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2250 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2251 : Erdos1011Row := ⟨[(78, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2254 : Erdos1011Row := ⟨[(1029, (1 : Int)), (5, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2256 : Erdos1011Row := ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2257 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2258 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2259 : Erdos1011Row := ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2260 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2261 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2262 : Erdos1011Row := ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2263 : Erdos1011Row := ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2264 : Erdos1011Row := ⟨[(89, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk107 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2250,n41SharedS10A6L5StarR127J101T2Kind0Row2251,n41SharedS10A6L5StarR127J101T2Kind0Row2254,n41SharedS10A6L5StarR127J101T2Kind0Row2256,n41SharedS10A6L5StarR127J101T2Kind0Row2257,n41SharedS10A6L5StarR127J101T2Kind0Row2258,n41SharedS10A6L5StarR127J101T2Kind0Row2259,n41SharedS10A6L5StarR127J101T2Kind0Row2260,n41SharedS10A6L5StarR127J101T2Kind0Row2261,n41SharedS10A6L5StarR127J101T2Kind0Row2262,n41SharedS10A6L5StarR127J101T2Kind0Row2263,n41SharedS10A6L5StarR127J101T2Kind0Row2264]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk107_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk107 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2250, 2251, 2254, 2256, 2257, 2258, 2259, 2260, 2261, 2262, 2263, 2264] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk107, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk107_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2250_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2250 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2250_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2251_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2251 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2251_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2254_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2254 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2254_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2256_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2256 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2256_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2257_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2257 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2257_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2258_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2258 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2258_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2259_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2259_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2260_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2260 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2260_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2261_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2261 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2261_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2262_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2262_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2263_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2263_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2264_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk107_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2264_sub
end ProofLab.Erdos1011N41
