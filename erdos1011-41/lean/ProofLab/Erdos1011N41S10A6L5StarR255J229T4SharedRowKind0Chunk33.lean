import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1193 : Erdos1011Row := ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1194 : Erdos1011Row := ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1195 : Erdos1011Row := ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1197 : Erdos1011Row := ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1199 : Erdos1011Row := ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1200 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1202 : Erdos1011Row := ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1205 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1207 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1209 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1210 : Erdos1011Row := ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1211 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1193,n41SharedS10A6L5StarR255J229T4Kind0Row1194,n41SharedS10A6L5StarR255J229T4Kind0Row1195,n41SharedS10A6L5StarR255J229T4Kind0Row1197,n41SharedS10A6L5StarR255J229T4Kind0Row1199,n41SharedS10A6L5StarR255J229T4Kind0Row1200,n41SharedS10A6L5StarR255J229T4Kind0Row1202,n41SharedS10A6L5StarR255J229T4Kind0Row1205,n41SharedS10A6L5StarR255J229T4Kind0Row1207,n41SharedS10A6L5StarR255J229T4Kind0Row1209,n41SharedS10A6L5StarR255J229T4Kind0Row1210,n41SharedS10A6L5StarR255J229T4Kind0Row1211]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk33_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1193, 1194, 1195, 1197, 1199, 1200, 1202, 1205, 1207, 1209, 1210, 1211] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk33, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1193_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1193 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1193_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1194_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1194 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1194_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1195_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1195 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1195_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1197_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1197 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1197_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1199_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1199 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1199_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1200_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1200 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1200_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1202_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1202 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1202_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1205_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1205 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1205_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1207_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1207 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1207_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1209_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1209 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1209_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1210_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1210 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1210_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1211_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1211 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1211_sub
end ProofLab.Erdos1011N41
