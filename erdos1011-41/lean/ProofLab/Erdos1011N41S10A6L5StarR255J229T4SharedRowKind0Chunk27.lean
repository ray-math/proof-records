import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1050 : Erdos1011Row := ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1052 : Erdos1011Row := ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1053 : Erdos1011Row := ⟨[(78, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1055 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1056 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1057 : Erdos1011Row := ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1061 : Erdos1011Row := ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1063 : Erdos1011Row := ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1066 : Erdos1011Row := ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1070 : Erdos1011Row := ⟨[(8, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1071 : Erdos1011Row := ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1047,n41SharedS10A6L5StarR255J229T4Kind0Row1050,n41SharedS10A6L5StarR255J229T4Kind0Row1052,n41SharedS10A6L5StarR255J229T4Kind0Row1053,n41SharedS10A6L5StarR255J229T4Kind0Row1055,n41SharedS10A6L5StarR255J229T4Kind0Row1056,n41SharedS10A6L5StarR255J229T4Kind0Row1057,n41SharedS10A6L5StarR255J229T4Kind0Row1061,n41SharedS10A6L5StarR255J229T4Kind0Row1063,n41SharedS10A6L5StarR255J229T4Kind0Row1066,n41SharedS10A6L5StarR255J229T4Kind0Row1070,n41SharedS10A6L5StarR255J229T4Kind0Row1071]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk27_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1047, 1050, 1052, 1053, 1055, 1056, 1057, 1061, 1063, 1066, 1070, 1071] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk27, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1047_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1047 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1047_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1050_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1050 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1050_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1052_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1052 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1052_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1053_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1053 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1053_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1055_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1055 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1055_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1056_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1056 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1056_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1057_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1057 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1057_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1061_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1061 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1061_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1063_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1063 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1063_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1066_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1066 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1066_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1070_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1070 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1070_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1071_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1071 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1071_sub
end ProofLab.Erdos1011N41
