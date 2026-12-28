import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1227 : Erdos1011Row := ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1228 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1229 : Erdos1011Row := ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1232 : Erdos1011Row := ⟨[(9, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1233 : Erdos1011Row := ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1234 : Erdos1011Row := ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1235 : Erdos1011Row := ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1237 : Erdos1011Row := ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1245 : Erdos1011Row := ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1247 : Erdos1011Row := ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1248 : Erdos1011Row := ⟨[(69, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1249 : Erdos1011Row := ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1227,n41SharedS10A6L5StarR255J229T3Kind0Row1228,n41SharedS10A6L5StarR255J229T3Kind0Row1229,n41SharedS10A6L5StarR255J229T3Kind0Row1232,n41SharedS10A6L5StarR255J229T3Kind0Row1233,n41SharedS10A6L5StarR255J229T3Kind0Row1234,n41SharedS10A6L5StarR255J229T3Kind0Row1235,n41SharedS10A6L5StarR255J229T3Kind0Row1237,n41SharedS10A6L5StarR255J229T3Kind0Row1245,n41SharedS10A6L5StarR255J229T3Kind0Row1247,n41SharedS10A6L5StarR255J229T3Kind0Row1248,n41SharedS10A6L5StarR255J229T3Kind0Row1249]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk41_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1227, 1228, 1229, 1232, 1233, 1234, 1235, 1237, 1245, 1247, 1248, 1249] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk41, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1227_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1227 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1227_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1228_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1228 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1228_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1229_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1229 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1229_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1232_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1232 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1232_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1233_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1233 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1233_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1234_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1234 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1234_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1235_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1235 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1235_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1237_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1237 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1237_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1245_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1245 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1245_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1247_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1247 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1247_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1248_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1248 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1248_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1249_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1249 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1249_sub
end ProofLab.Erdos1011N41
