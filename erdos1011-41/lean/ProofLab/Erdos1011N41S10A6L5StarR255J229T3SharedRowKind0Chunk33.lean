import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1066 : Erdos1011Row := ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1070 : Erdos1011Row := ⟨[(8, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1071 : Erdos1011Row := ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1072 : Erdos1011Row := ⟨[(36, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1073 : Erdos1011Row := ⟨[(37, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1077 : Erdos1011Row := ⟨[(58, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1079 : Erdos1011Row := ⟨[(68, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1080 : Erdos1011Row := ⟨[(78, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1083 : Erdos1011Row := ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1084 : Erdos1011Row := ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1085 : Erdos1011Row := ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1087 : Erdos1011Row := ⟨[(35, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1066,n41SharedS10A6L5StarR255J229T3Kind0Row1070,n41SharedS10A6L5StarR255J229T3Kind0Row1071,n41SharedS10A6L5StarR255J229T3Kind0Row1072,n41SharedS10A6L5StarR255J229T3Kind0Row1073,n41SharedS10A6L5StarR255J229T3Kind0Row1077,n41SharedS10A6L5StarR255J229T3Kind0Row1079,n41SharedS10A6L5StarR255J229T3Kind0Row1080,n41SharedS10A6L5StarR255J229T3Kind0Row1083,n41SharedS10A6L5StarR255J229T3Kind0Row1084,n41SharedS10A6L5StarR255J229T3Kind0Row1085,n41SharedS10A6L5StarR255J229T3Kind0Row1087]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk33_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1066, 1070, 1071, 1072, 1073, 1077, 1079, 1080, 1083, 1084, 1085, 1087] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk33, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1066_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1066 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1066_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1070_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1070 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1070_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1071_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1071 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1071_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1072_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1072 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1072_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1073_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1073 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1073_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1077_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1077 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1077_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1079_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1079 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1079_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1080_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1080 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1080_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1083_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1083 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1083_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1084_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1084 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1084_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1085_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1085 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1085_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1087_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1087 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1087_sub
end ProofLab.Erdos1011N41
