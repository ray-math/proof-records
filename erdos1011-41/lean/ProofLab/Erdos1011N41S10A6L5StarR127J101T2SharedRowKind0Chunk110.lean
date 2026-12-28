import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2302 : Erdos1011Row := ⟨[(89, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2305 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2307 : Erdos1011Row := ⟨[(39, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2308 : Erdos1011Row := ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2309 : Erdos1011Row := ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2310 : Erdos1011Row := ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2315 : Erdos1011Row := ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2317 : Erdos1011Row := ⟨[(7, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2318 : Erdos1011Row := ⟨[(8, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2319 : Erdos1011Row := ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2320 : Erdos1011Row := ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk110 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2302,n41SharedS10A6L5StarR127J101T2Kind0Row2304,n41SharedS10A6L5StarR127J101T2Kind0Row2305,n41SharedS10A6L5StarR127J101T2Kind0Row2307,n41SharedS10A6L5StarR127J101T2Kind0Row2308,n41SharedS10A6L5StarR127J101T2Kind0Row2309,n41SharedS10A6L5StarR127J101T2Kind0Row2310,n41SharedS10A6L5StarR127J101T2Kind0Row2315,n41SharedS10A6L5StarR127J101T2Kind0Row2317,n41SharedS10A6L5StarR127J101T2Kind0Row2318,n41SharedS10A6L5StarR127J101T2Kind0Row2319,n41SharedS10A6L5StarR127J101T2Kind0Row2320]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk110_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk110 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2302, 2304, 2305, 2307, 2308, 2309, 2310, 2315, 2317, 2318, 2319, 2320] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk110, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk110_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2302_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2302 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2302_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2304_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2304 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2304_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2305_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2305 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2305_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2307_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2307 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2307_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2308_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2308 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2308_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2309_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2309 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2309_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2310_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2310 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2310_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2315_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2315 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2315_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2317_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2317 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2317_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2318_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2318 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2318_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2319_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2319 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2319_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2320_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2320 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk110_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2320_sub
end ProofLab.Erdos1011N41
