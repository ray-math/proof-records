import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1262 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1268 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1273 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1275 : Erdos1011Row := ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1282 : Erdos1011Row := ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1297 : Erdos1011Row := ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1298 : Erdos1011Row := ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1314 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1317 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1319 : Erdos1011Row := ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1320 : Erdos1011Row := ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1262,n41SharedS10A6L5StarR511J229T2Kind0Row1264,n41SharedS10A6L5StarR511J229T2Kind0Row1268,n41SharedS10A6L5StarR511J229T2Kind0Row1273,n41SharedS10A6L5StarR511J229T2Kind0Row1275,n41SharedS10A6L5StarR511J229T2Kind0Row1282,n41SharedS10A6L5StarR511J229T2Kind0Row1297,n41SharedS10A6L5StarR511J229T2Kind0Row1298,n41SharedS10A6L5StarR511J229T2Kind0Row1314,n41SharedS10A6L5StarR511J229T2Kind0Row1317,n41SharedS10A6L5StarR511J229T2Kind0Row1319,n41SharedS10A6L5StarR511J229T2Kind0Row1320]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk33_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1262, 1264, 1268, 1273, 1275, 1282, 1297, 1298, 1314, 1317, 1319, 1320] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk33, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1262_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1262 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1262_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1264_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1264 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1264_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1268_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1268 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1268_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1273_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1273 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1273_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1275_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1275 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1275_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1282_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1282 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1282_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1297_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1297 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1297_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1298_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1298 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1298_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1314_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1314 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1314_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1317_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1317 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1317_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1319_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1319 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1319_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1320_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1320 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1320_sub
end ProofLab.Erdos1011N41
