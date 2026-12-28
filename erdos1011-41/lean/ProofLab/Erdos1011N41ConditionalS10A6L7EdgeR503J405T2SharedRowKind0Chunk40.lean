import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1269 : Erdos1011Row := ⟨[(4, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1270 : Erdos1011Row := ⟨[(7, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1271 : Erdos1011Row := ⟨[(8, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1272 : Erdos1011Row := ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1273 : Erdos1011Row := ⟨[(24, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1274 : Erdos1011Row := ⟨[(27, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1275 : Erdos1011Row := ⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1276 : Erdos1011Row := ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1277 : Erdos1011Row := ⟨[(47, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1278 : Erdos1011Row := ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1279 : Erdos1011Row := ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1280 : Erdos1011Row := ⟨[(78, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1269,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1270,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1271,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1272,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1273,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1274,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1275,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1276,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1277,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1278,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1279,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1280]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1269_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1269 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1269_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1270_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1270 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1270_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1271_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1271 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1271_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1272_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1272 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1272_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1273_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1273 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1273_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1274_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1274 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1274_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1275_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1275 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1275_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1276_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1276 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1276_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1277_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1277 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1277_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1278_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1278 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1278_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1279_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1279 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1279_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1280_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1280 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1280_sub
end ProofLab.Erdos1011N41
