import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1169 : Erdos1011Row := ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1171 : Erdos1011Row := ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1172 : Erdos1011Row := ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1175 : Erdos1011Row := ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1177 : Erdos1011Row := ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1178 : Erdos1011Row := ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1180 : Erdos1011Row := ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1183 : Erdos1011Row := ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1184 : Erdos1011Row := ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1188 : Erdos1011Row := ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1191 : Erdos1011Row := ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1192 : Erdos1011Row := ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk32 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1169,n41SharedS10A6L5StarR255J229T4Kind0Row1171,n41SharedS10A6L5StarR255J229T4Kind0Row1172,n41SharedS10A6L5StarR255J229T4Kind0Row1175,n41SharedS10A6L5StarR255J229T4Kind0Row1177,n41SharedS10A6L5StarR255J229T4Kind0Row1178,n41SharedS10A6L5StarR255J229T4Kind0Row1180,n41SharedS10A6L5StarR255J229T4Kind0Row1183,n41SharedS10A6L5StarR255J229T4Kind0Row1184,n41SharedS10A6L5StarR255J229T4Kind0Row1188,n41SharedS10A6L5StarR255J229T4Kind0Row1191,n41SharedS10A6L5StarR255J229T4Kind0Row1192]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk32_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1169, 1171, 1172, 1175, 1177, 1178, 1180, 1183, 1184, 1188, 1191, 1192] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk32, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk32_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1169_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1169 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1169_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1171_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1171 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1171_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1172_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1172 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1172_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1175_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1175 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1175_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1177_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1177 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1177_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1178_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1178 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1178_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1180_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1180 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1180_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1183_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1183 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1183_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1184_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1184 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1184_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1188_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1188 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1188_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1191_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1191 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1191_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1192_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1192 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1192_sub
end ProofLab.Erdos1011N41
