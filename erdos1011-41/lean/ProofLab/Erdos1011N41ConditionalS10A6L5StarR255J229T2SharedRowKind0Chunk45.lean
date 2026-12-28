import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1272 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1273 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1275 : Erdos1011Row := ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1276 : Erdos1011Row := ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1277 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1281 : Erdos1011Row := ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1282 : Erdos1011Row := ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1283 : Erdos1011Row := ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1284 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1288 : Erdos1011Row := ⟨[(69, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1292 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1294 : Erdos1011Row := ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1272,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1273,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1275,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1276,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1277,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1281,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1282,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1283,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1284,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1288,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1292,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1294]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1272, 1273, 1275, 1276, 1277, 1281, 1282, 1283, 1284, 1288, 1292, 1294] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1272_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1272 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1272_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1273_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1273 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1273_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1275_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1275 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1275_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1276_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1276 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1276_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1277_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1277 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1277_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1281_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1281 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1281_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1282_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1282 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1282_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1283_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1283 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1283_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1284_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1284 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1284_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1288_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1288 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1288_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1292_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1292 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1292_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1294_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1294 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1294_sub
end ProofLab.Erdos1011N41
