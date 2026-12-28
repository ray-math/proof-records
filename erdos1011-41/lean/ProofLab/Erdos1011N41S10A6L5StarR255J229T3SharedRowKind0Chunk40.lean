import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1207 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1209 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1210 : Erdos1011Row := ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1211 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1212 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1213 : Erdos1011Row := ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1215 : Erdos1011Row := ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1216 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1218 : Erdos1011Row := ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1220 : Erdos1011Row := ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1224 : Erdos1011Row := ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1225 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk40 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1207,n41SharedS10A6L5StarR255J229T3Kind0Row1209,n41SharedS10A6L5StarR255J229T3Kind0Row1210,n41SharedS10A6L5StarR255J229T3Kind0Row1211,n41SharedS10A6L5StarR255J229T3Kind0Row1212,n41SharedS10A6L5StarR255J229T3Kind0Row1213,n41SharedS10A6L5StarR255J229T3Kind0Row1215,n41SharedS10A6L5StarR255J229T3Kind0Row1216,n41SharedS10A6L5StarR255J229T3Kind0Row1218,n41SharedS10A6L5StarR255J229T3Kind0Row1220,n41SharedS10A6L5StarR255J229T3Kind0Row1224,n41SharedS10A6L5StarR255J229T3Kind0Row1225]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk40_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1207, 1209, 1210, 1211, 1212, 1213, 1215, 1216, 1218, 1220, 1224, 1225] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk40, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk40_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1207_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1207 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1207_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1209_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1209 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1209_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1210_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1210 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1210_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1211_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1211 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1211_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1212_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1212 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1212_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1213_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1213 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1213_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1215_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1215 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1215_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1216_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1216 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1216_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1218_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1218 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1218_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1220_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1220 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1220_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1224_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1224 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1224_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1225_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1225 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1225_sub
end ProofLab.Erdos1011N41
