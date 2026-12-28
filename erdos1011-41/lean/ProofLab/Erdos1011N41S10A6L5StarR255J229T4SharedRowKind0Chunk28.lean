import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1072 : Erdos1011Row := ⟨[(36, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1073 : Erdos1011Row := ⟨[(37, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1077 : Erdos1011Row := ⟨[(58, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1083 : Erdos1011Row := ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1084 : Erdos1011Row := ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1085 : Erdos1011Row := ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1087 : Erdos1011Row := ⟨[(35, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1088 : Erdos1011Row := ⟨[(36, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1089 : Erdos1011Row := ⟨[(37, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1100 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk28 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1072,n41SharedS10A6L5StarR255J229T4Kind0Row1073,n41SharedS10A6L5StarR255J229T4Kind0Row1077,n41SharedS10A6L5StarR255J229T4Kind0Row1083,n41SharedS10A6L5StarR255J229T4Kind0Row1084,n41SharedS10A6L5StarR255J229T4Kind0Row1085,n41SharedS10A6L5StarR255J229T4Kind0Row1087,n41SharedS10A6L5StarR255J229T4Kind0Row1088,n41SharedS10A6L5StarR255J229T4Kind0Row1089,n41SharedS10A6L5StarR255J229T4Kind0Row1098,n41SharedS10A6L5StarR255J229T4Kind0Row1099,n41SharedS10A6L5StarR255J229T4Kind0Row1100]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk28_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1072, 1073, 1077, 1083, 1084, 1085, 1087, 1088, 1089, 1098, 1099, 1100] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk28, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk28_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1072_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1072 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1072_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1073_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1073 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1073_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1077_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1077 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1077_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1083_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1083 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1083_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1084_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1084 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1084_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1085_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1085 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1085_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1087_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1087 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1087_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1088_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1088 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1088_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1089_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1089 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1089_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1098_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1098 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1098_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1099_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1099 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1099_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1100_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1100 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1100_sub
end ProofLab.Erdos1011N41
