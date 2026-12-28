import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1166 : Erdos1011Row := ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1178 : Erdos1011Row := ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1197 : Erdos1011Row := ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1200 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1205 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1207 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1211 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1216 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1218 : Erdos1011Row := ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1225 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1254 : Erdos1011Row := ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1257 : Erdos1011Row := ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1166,n41SharedS10A6L5StarR511J229T2Kind0Row1178,n41SharedS10A6L5StarR511J229T2Kind0Row1197,n41SharedS10A6L5StarR511J229T2Kind0Row1200,n41SharedS10A6L5StarR511J229T2Kind0Row1205,n41SharedS10A6L5StarR511J229T2Kind0Row1207,n41SharedS10A6L5StarR511J229T2Kind0Row1211,n41SharedS10A6L5StarR511J229T2Kind0Row1216,n41SharedS10A6L5StarR511J229T2Kind0Row1218,n41SharedS10A6L5StarR511J229T2Kind0Row1225,n41SharedS10A6L5StarR511J229T2Kind0Row1254,n41SharedS10A6L5StarR511J229T2Kind0Row1257]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk32_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1166, 1178, 1197, 1200, 1205, 1207, 1211, 1216, 1218, 1225, 1254, 1257] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk32, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk32_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1166_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1166 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1166_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1178_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1178 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1178_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1197_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1197 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1197_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1200_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1200 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1200_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1205_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1205 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1205_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1207_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1207 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1207_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1211_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1211 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1211_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1216_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1216 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1216_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1218_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1218 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1218_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1225_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1225 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1225_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1254_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1254 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1254_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1257_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1257 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1257_sub
end ProofLab.Erdos1011N41
