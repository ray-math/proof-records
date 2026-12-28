import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1262 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1267 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1268 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1270 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1272 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1273 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1275 : Erdos1011Row := ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1277 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1282 : Erdos1011Row := ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1284 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1292 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk36 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1262,n41SharedS10A6L5StarR255J229T4Kind0Row1264,n41SharedS10A6L5StarR255J229T4Kind0Row1267,n41SharedS10A6L5StarR255J229T4Kind0Row1268,n41SharedS10A6L5StarR255J229T4Kind0Row1270,n41SharedS10A6L5StarR255J229T4Kind0Row1272,n41SharedS10A6L5StarR255J229T4Kind0Row1273,n41SharedS10A6L5StarR255J229T4Kind0Row1275,n41SharedS10A6L5StarR255J229T4Kind0Row1277,n41SharedS10A6L5StarR255J229T4Kind0Row1282,n41SharedS10A6L5StarR255J229T4Kind0Row1284,n41SharedS10A6L5StarR255J229T4Kind0Row1292]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk36_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1262, 1264, 1267, 1268, 1270, 1272, 1273, 1275, 1277, 1282, 1284, 1292] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk36, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk36_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1262_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1262 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1262_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1264_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1264 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1264_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1267_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1267 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1267_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1268_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1268 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1268_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1270_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1270 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1270_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1272_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1272 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1272_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1273_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1273 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1273_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1275_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1275 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1275_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1277_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1277 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1277_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1282_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1282 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1282_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1284_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1284 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1284_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1292_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1292 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1292_sub
end ProofLab.Erdos1011N41
