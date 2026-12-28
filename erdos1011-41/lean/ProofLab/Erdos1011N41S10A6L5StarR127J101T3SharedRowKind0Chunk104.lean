import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2298 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2300 : Erdos1011Row := ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2301 : Erdos1011Row := ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2302 : Erdos1011Row := ⟨[(89, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2308 : Erdos1011Row := ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2309 : Erdos1011Row := ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2310 : Erdos1011Row := ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2315 : Erdos1011Row := ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2317 : Erdos1011Row := ⟨[(7, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2318 : Erdos1011Row := ⟨[(8, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk104 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2298,n41SharedS10A6L5StarR127J101T3Kind0Row2299,n41SharedS10A6L5StarR127J101T3Kind0Row2300,n41SharedS10A6L5StarR127J101T3Kind0Row2301,n41SharedS10A6L5StarR127J101T3Kind0Row2302,n41SharedS10A6L5StarR127J101T3Kind0Row2304,n41SharedS10A6L5StarR127J101T3Kind0Row2308,n41SharedS10A6L5StarR127J101T3Kind0Row2309,n41SharedS10A6L5StarR127J101T3Kind0Row2310,n41SharedS10A6L5StarR127J101T3Kind0Row2315,n41SharedS10A6L5StarR127J101T3Kind0Row2317,n41SharedS10A6L5StarR127J101T3Kind0Row2318]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk104_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk104 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2298, 2299, 2300, 2301, 2302, 2304, 2308, 2309, 2310, 2315, 2317, 2318] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk104, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk104_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2298_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2298 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2298_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2299_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2299 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2299_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2300_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2300 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2300_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2301_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2301 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2301_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2302_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2302 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2302_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2304_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2304 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2304_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2308_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2308 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2308_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2309_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2309 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2309_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2310_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2310 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2310_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2315_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2315 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2315_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2317_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2317 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2317_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2318_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2318 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk104_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2318_sub
end ProofLab.Erdos1011N41
