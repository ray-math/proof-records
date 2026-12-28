import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1088 : Erdos1011Row := ⟨[(36, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1089 : Erdos1011Row := ⟨[(37, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1093 : Erdos1011Row := ⟨[(58, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1095 : Erdos1011Row := ⟨[(68, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1096 : Erdos1011Row := ⟨[(78, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1100 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1104 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1106 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1107 : Erdos1011Row := ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1109 : Erdos1011Row := ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk34 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1088,n41SharedS10A6L5StarR255J229T3Kind0Row1089,n41SharedS10A6L5StarR255J229T3Kind0Row1093,n41SharedS10A6L5StarR255J229T3Kind0Row1095,n41SharedS10A6L5StarR255J229T3Kind0Row1096,n41SharedS10A6L5StarR255J229T3Kind0Row1098,n41SharedS10A6L5StarR255J229T3Kind0Row1099,n41SharedS10A6L5StarR255J229T3Kind0Row1100,n41SharedS10A6L5StarR255J229T3Kind0Row1104,n41SharedS10A6L5StarR255J229T3Kind0Row1106,n41SharedS10A6L5StarR255J229T3Kind0Row1107,n41SharedS10A6L5StarR255J229T3Kind0Row1109]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk34_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1088, 1089, 1093, 1095, 1096, 1098, 1099, 1100, 1104, 1106, 1107, 1109] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk34, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk34_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1088_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1088 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1088_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1089_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1089 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1089_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1093_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1093 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1093_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1095_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1095 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1095_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1096_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1096 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1096_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1098_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1098 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1098_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1099_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1099 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1099_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1100_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1100 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1100_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1104_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1104 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1104_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1106_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1106 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1106_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1107_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1107 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1107_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1109_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1109 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1109_sub
end ProofLab.Erdos1011N41
