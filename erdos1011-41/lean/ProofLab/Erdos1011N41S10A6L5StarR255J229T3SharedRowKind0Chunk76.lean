import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2083 : Erdos1011Row := ⟨[(9, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2084 : Erdos1011Row := ⟨[(35, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2085 : Erdos1011Row := ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2089 : Erdos1011Row := ⟨[(58, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2090 : Erdos1011Row := ⟨[(59, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2091 : Erdos1011Row := ⟨[(68, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2092 : Erdos1011Row := ⟨[(69, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2096 : Erdos1011Row := ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2097 : Erdos1011Row := ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2100 : Erdos1011Row := ⟨[(35, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2101 : Erdos1011Row := ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2105 : Erdos1011Row := ⟨[(58, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk76 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2083,n41SharedS10A6L5StarR255J229T3Kind0Row2084,n41SharedS10A6L5StarR255J229T3Kind0Row2085,n41SharedS10A6L5StarR255J229T3Kind0Row2089,n41SharedS10A6L5StarR255J229T3Kind0Row2090,n41SharedS10A6L5StarR255J229T3Kind0Row2091,n41SharedS10A6L5StarR255J229T3Kind0Row2092,n41SharedS10A6L5StarR255J229T3Kind0Row2096,n41SharedS10A6L5StarR255J229T3Kind0Row2097,n41SharedS10A6L5StarR255J229T3Kind0Row2100,n41SharedS10A6L5StarR255J229T3Kind0Row2101,n41SharedS10A6L5StarR255J229T3Kind0Row2105]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk76_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk76 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2083, 2084, 2085, 2089, 2090, 2091, 2092, 2096, 2097, 2100, 2101, 2105] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk76, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk76_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2083_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2083 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2083_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2084_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2084 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2084_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2085_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2085 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2085_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2089_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2089 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2089_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2090_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2090 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2090_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2091_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2091 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2091_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2092_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2092 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2092_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2096_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2096 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2096_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2097_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2097 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2097_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2100_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2100 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2100_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2101_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2101 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2101_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2105_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2105 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2105_sub
end ProofLab.Erdos1011N41
