import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2261 : Erdos1011Row := ⟨[(59, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2262 : Erdos1011Row := ⟨[(78, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2263 : Erdos1011Row := ⟨[(79, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2266 : Erdos1011Row := ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2267 : Erdos1011Row := ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2272 : Erdos1011Row := ⟨[(59, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2273 : Erdos1011Row := ⟨[(78, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2274 : Erdos1011Row := ⟨[(79, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2279 : Erdos1011Row := ⟨[(28, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2280 : Erdos1011Row := ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2282 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2283 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk83 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2261,n41SharedS10A6L5StarR255J229T3Kind0Row2262,n41SharedS10A6L5StarR255J229T3Kind0Row2263,n41SharedS10A6L5StarR255J229T3Kind0Row2266,n41SharedS10A6L5StarR255J229T3Kind0Row2267,n41SharedS10A6L5StarR255J229T3Kind0Row2272,n41SharedS10A6L5StarR255J229T3Kind0Row2273,n41SharedS10A6L5StarR255J229T3Kind0Row2274,n41SharedS10A6L5StarR255J229T3Kind0Row2279,n41SharedS10A6L5StarR255J229T3Kind0Row2280,n41SharedS10A6L5StarR255J229T3Kind0Row2282,n41SharedS10A6L5StarR255J229T3Kind0Row2283]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk83_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk83 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2261, 2262, 2263, 2266, 2267, 2272, 2273, 2274, 2279, 2280, 2282, 2283] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk83, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk83_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2261_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2261 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2261_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2262_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2262 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2262_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2263_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2263 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2263_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2266_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2266 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2266_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2267_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2267 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2267_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2272_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2272 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2272_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2273_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2273 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2273_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2274_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2274 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2274_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2279_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2279 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2279_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2280_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2280 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2280_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2282_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2282 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2282_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2283_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2283 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2283_sub
end ProofLab.Erdos1011N41
