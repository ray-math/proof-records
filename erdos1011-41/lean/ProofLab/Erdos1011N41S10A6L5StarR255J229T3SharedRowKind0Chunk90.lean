import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2438 : Erdos1011Row := ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2440 : Erdos1011Row := ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2441 : Erdos1011Row := ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2442 : Erdos1011Row := ⟨[(78, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2443 : Erdos1011Row := ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2444 : Erdos1011Row := ⟨[(89, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2446 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2447 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2451 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk90 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2433,n41SharedS10A6L5StarR255J229T3Kind0Row2434,n41SharedS10A6L5StarR255J229T3Kind0Row2437,n41SharedS10A6L5StarR255J229T3Kind0Row2438,n41SharedS10A6L5StarR255J229T3Kind0Row2440,n41SharedS10A6L5StarR255J229T3Kind0Row2441,n41SharedS10A6L5StarR255J229T3Kind0Row2442,n41SharedS10A6L5StarR255J229T3Kind0Row2443,n41SharedS10A6L5StarR255J229T3Kind0Row2444,n41SharedS10A6L5StarR255J229T3Kind0Row2446,n41SharedS10A6L5StarR255J229T3Kind0Row2447,n41SharedS10A6L5StarR255J229T3Kind0Row2451]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk90_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk90 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2433, 2434, 2437, 2438, 2440, 2441, 2442, 2443, 2444, 2446, 2447, 2451] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk90, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk90_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2433_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2433 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2433_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2434_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2434 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2434_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2437_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2437 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2437_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2438_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2438 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2438_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2440_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2440 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2440_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2441_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2441 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2441_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2442_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2442 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2442_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2443_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2443 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2443_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2444_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2444 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2444_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2446_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2446 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2446_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2447_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2447 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2447_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2451_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2451 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk90_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2451_sub
end ProofLab.Erdos1011N41
