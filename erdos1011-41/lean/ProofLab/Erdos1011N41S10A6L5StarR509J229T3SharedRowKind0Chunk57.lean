import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row2113 : Erdos1011Row := ⟨[(48, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2116 : Erdos1011Row := ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2118 : Erdos1011Row := ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2123 : Erdos1011Row := ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2124 : Erdos1011Row := ⟨[(16, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2127 : Erdos1011Row := ⟨[(45, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2128 : Erdos1011Row := ⟨[(46, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2129 : Erdos1011Row := ⟨[(48, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2134 : Erdos1011Row := ⟨[(68, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2141 : Erdos1011Row := ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2143 : Erdos1011Row := ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row2144 : Erdos1011Row := ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk57 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row2113,n41SharedS10A6L5StarR509J229T3Kind0Row2116,n41SharedS10A6L5StarR509J229T3Kind0Row2118,n41SharedS10A6L5StarR509J229T3Kind0Row2123,n41SharedS10A6L5StarR509J229T3Kind0Row2124,n41SharedS10A6L5StarR509J229T3Kind0Row2127,n41SharedS10A6L5StarR509J229T3Kind0Row2128,n41SharedS10A6L5StarR509J229T3Kind0Row2129,n41SharedS10A6L5StarR509J229T3Kind0Row2134,n41SharedS10A6L5StarR509J229T3Kind0Row2141,n41SharedS10A6L5StarR509J229T3Kind0Row2143,n41SharedS10A6L5StarR509J229T3Kind0Row2144]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk57_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk57 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [2113, 2116, 2118, 2123, 2124, 2127, 2128, 2129, 2134, 2141, 2143, 2144] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk57, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk57_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2113_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2113 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2113_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2116_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2116 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2116_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2118_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2118 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2118_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2123_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2123 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2123_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2124_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2124 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2124_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2127_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2127 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2127_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2128_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2128 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2128_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2129_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2129 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2129_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2134_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2134 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2134_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2141_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2141 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2141_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2143_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2143 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2143_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row2144_sub : n41SharedS10A6L5StarR509J229T3Kind0Row2144 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk57_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row2144_sub
end ProofLab.Erdos1011N41
