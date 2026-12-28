import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2238 : Erdos1011Row := ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2240 : Erdos1011Row := ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2249 : Erdos1011Row := ⟨[(58, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2250 : Erdos1011Row := ⟨[(59, (1 : Int)), (1028, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2256 : Erdos1011Row := ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2257 : Erdos1011Row := ⟨[(8, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2258 : Erdos1011Row := ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2259 : Erdos1011Row := ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2260 : Erdos1011Row := ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2261 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2266 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2272 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk71 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2238,n41SharedS10A6L5StarR127J101T4Kind0Row2240,n41SharedS10A6L5StarR127J101T4Kind0Row2249,n41SharedS10A6L5StarR127J101T4Kind0Row2250,n41SharedS10A6L5StarR127J101T4Kind0Row2256,n41SharedS10A6L5StarR127J101T4Kind0Row2257,n41SharedS10A6L5StarR127J101T4Kind0Row2258,n41SharedS10A6L5StarR127J101T4Kind0Row2259,n41SharedS10A6L5StarR127J101T4Kind0Row2260,n41SharedS10A6L5StarR127J101T4Kind0Row2261,n41SharedS10A6L5StarR127J101T4Kind0Row2266,n41SharedS10A6L5StarR127J101T4Kind0Row2272]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk71_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk71 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2238, 2240, 2249, 2250, 2256, 2257, 2258, 2259, 2260, 2261, 2266, 2272] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk71, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk71_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2238_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2238 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2238_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2240_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2240 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2240_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2249_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2249 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2249_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2250_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2250 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2250_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2256_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2256 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2256_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2257_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2257 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2257_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2258_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2258 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2258_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2259_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2259_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2260_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2260 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2260_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2261_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2261 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2261_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2266_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2266_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2272_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk71_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2272_sub
end ProofLab.Erdos1011N41
