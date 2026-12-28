import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1256 : Erdos1011Row := ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1257 : Erdos1011Row := ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1258 : Erdos1011Row := ⟨[(39, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1259 : Erdos1011Row := ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1262 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1265 : Erdos1011Row := ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1266 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1267 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1268 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1269 : Erdos1011Row := ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1270 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1256,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1257,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1258,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1259,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1262,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1264,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1265,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1266,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1267,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1268,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1269,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1270]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1256, 1257, 1258, 1259, 1262, 1264, 1265, 1266, 1267, 1268, 1269, 1270] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1256_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1256 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1256_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1257_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1257 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1257_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1258_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1258 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1258_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1259_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1259 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1259_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1262_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1262 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1262_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1264_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1264 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1264_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1265_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1265 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1265_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1266_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1266 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1266_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1267_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1267 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1267_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1268_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1268 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1268_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1269_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1269 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1269_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1270_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1270 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1270_sub
end ProofLab.Erdos1011N41
