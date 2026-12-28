import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1250 : Erdos1011Row := ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1251 : Erdos1011Row := ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1252 : Erdos1011Row := ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1254 : Erdos1011Row := ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1256 : Erdos1011Row := ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1257 : Erdos1011Row := ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1259 : Erdos1011Row := ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1262 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1266 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1267 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1268 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1250,n41SharedS10A6L5StarR255J229T3Kind0Row1251,n41SharedS10A6L5StarR255J229T3Kind0Row1252,n41SharedS10A6L5StarR255J229T3Kind0Row1254,n41SharedS10A6L5StarR255J229T3Kind0Row1256,n41SharedS10A6L5StarR255J229T3Kind0Row1257,n41SharedS10A6L5StarR255J229T3Kind0Row1259,n41SharedS10A6L5StarR255J229T3Kind0Row1262,n41SharedS10A6L5StarR255J229T3Kind0Row1264,n41SharedS10A6L5StarR255J229T3Kind0Row1266,n41SharedS10A6L5StarR255J229T3Kind0Row1267,n41SharedS10A6L5StarR255J229T3Kind0Row1268]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk42_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1250, 1251, 1252, 1254, 1256, 1257, 1259, 1262, 1264, 1266, 1267, 1268] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk42, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1250_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1250 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1250_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1251_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1251 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1251_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1252_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1252 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1252_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1254_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1254 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1254_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1256_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1256 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1256_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1257_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1257 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1257_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1259_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1259 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1259_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1262_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1262 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1262_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1264_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1264 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1264_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1266_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1266 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1266_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1267_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1267 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1267_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1268_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1268 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1268_sub
end ProofLab.Erdos1011N41
