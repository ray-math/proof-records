import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row2127 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2128 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2132 : Erdos1011Row := ⟨[(58, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2133 : Erdos1011Row := ⟨[(59, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2134 : Erdos1011Row := ⟨[(68, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2135 : Erdos1011Row := ⟨[(69, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2141 : Erdos1011Row := ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2142 : Erdos1011Row := ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2143 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2144 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2148 : Erdos1011Row := ⟨[(58, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row2149 : Erdos1011Row := ⟨[(59, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk78 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row2127,n41SharedS10A6L5StarR255J229T3Kind0Row2128,n41SharedS10A6L5StarR255J229T3Kind0Row2132,n41SharedS10A6L5StarR255J229T3Kind0Row2133,n41SharedS10A6L5StarR255J229T3Kind0Row2134,n41SharedS10A6L5StarR255J229T3Kind0Row2135,n41SharedS10A6L5StarR255J229T3Kind0Row2141,n41SharedS10A6L5StarR255J229T3Kind0Row2142,n41SharedS10A6L5StarR255J229T3Kind0Row2143,n41SharedS10A6L5StarR255J229T3Kind0Row2144,n41SharedS10A6L5StarR255J229T3Kind0Row2148,n41SharedS10A6L5StarR255J229T3Kind0Row2149]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk78_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk78 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [2127, 2128, 2132, 2133, 2134, 2135, 2141, 2142, 2143, 2144, 2148, 2149] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk78, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk78_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2127_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2127 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2127_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2128_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2128 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2128_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2132_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2132 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2132_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2133_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2133 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2133_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2134_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2134 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2134_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2135_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2135 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2135_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2141_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2141 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2141_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2142_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2142 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2142_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2143_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2143 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2143_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2144_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2144 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2144_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2148_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2148 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2148_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row2149_sub : n41SharedS10A6L5StarR255J229T3Kind0Row2149 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row2149_sub
end ProofLab.Erdos1011N41
