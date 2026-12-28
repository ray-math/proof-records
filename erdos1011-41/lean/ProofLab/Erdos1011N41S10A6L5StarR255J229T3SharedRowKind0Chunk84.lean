import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2285 : Erdos1011Row := ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2291 : Erdos1011Row := ⟨[(8, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2292 : Erdos1011Row := ⟨[(9, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2295 : Erdos1011Row := ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2296 : Erdos1011Row := ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2298 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2300 : Erdos1011Row := ⟨[(78, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2301 : Erdos1011Row := ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2302 : Erdos1011Row := ⟨[(89, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2305 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk84 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2285,n41SharedS10A6L5StarR255J229T3Kind0Row2291,n41SharedS10A6L5StarR255J229T3Kind0Row2292,n41SharedS10A6L5StarR255J229T3Kind0Row2295,n41SharedS10A6L5StarR255J229T3Kind0Row2296,n41SharedS10A6L5StarR255J229T3Kind0Row2298,n41SharedS10A6L5StarR255J229T3Kind0Row2299,n41SharedS10A6L5StarR255J229T3Kind0Row2300,n41SharedS10A6L5StarR255J229T3Kind0Row2301,n41SharedS10A6L5StarR255J229T3Kind0Row2302,n41SharedS10A6L5StarR255J229T3Kind0Row2304,n41SharedS10A6L5StarR255J229T3Kind0Row2305]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk84_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2285, 2291, 2292, 2295, 2296, 2298, 2299, 2300, 2301, 2302, 2304, 2305] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk84, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk84_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2285_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2285 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2285_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2291_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2291 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2291_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2292_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2292 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2292_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2295_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2295 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2295_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2296_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2296 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2296_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2298_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2298 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2298_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2299_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2299 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2299_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2300_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2300 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2300_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2301_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2301 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2301_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2302_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2302 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2302_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2304_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2304 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2304_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2305_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2305 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2305_sub
end ProofLab.Erdos1011N41
