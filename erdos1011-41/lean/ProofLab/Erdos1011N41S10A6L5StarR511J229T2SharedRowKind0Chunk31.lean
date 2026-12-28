import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1131 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1136 : Erdos1011Row := ⟨[(58, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1138 : Erdos1011Row := ⟨[(68, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1144 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1152 : Erdos1011Row := ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1154 : Erdos1011Row := ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1158 : Erdos1011Row := ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1159 : Erdos1011Row := ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1160 : Erdos1011Row := ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1162 : Erdos1011Row := ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1164 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1165 : Erdos1011Row := ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk31 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1131,n41SharedS10A6L5StarR511J229T2Kind0Row1136,n41SharedS10A6L5StarR511J229T2Kind0Row1138,n41SharedS10A6L5StarR511J229T2Kind0Row1144,n41SharedS10A6L5StarR511J229T2Kind0Row1152,n41SharedS10A6L5StarR511J229T2Kind0Row1154,n41SharedS10A6L5StarR511J229T2Kind0Row1158,n41SharedS10A6L5StarR511J229T2Kind0Row1159,n41SharedS10A6L5StarR511J229T2Kind0Row1160,n41SharedS10A6L5StarR511J229T2Kind0Row1162,n41SharedS10A6L5StarR511J229T2Kind0Row1164,n41SharedS10A6L5StarR511J229T2Kind0Row1165]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk31_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1131, 1136, 1138, 1144, 1152, 1154, 1158, 1159, 1160, 1162, 1164, 1165] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk31, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk31_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1131_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1131 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1131_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1136_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1136 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1136_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1138_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1138 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1138_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1144_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1144 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1144_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1152_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1152 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1152_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1154_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1154 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1154_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1158_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1158 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1158_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1159_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1159 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1159_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1160_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1160 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1160_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1162_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1162 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1162_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1164_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1164 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1164_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1165_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1165 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1165_sub
end ProofLab.Erdos1011N41
