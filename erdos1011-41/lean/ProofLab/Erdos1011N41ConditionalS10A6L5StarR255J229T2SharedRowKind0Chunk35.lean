import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1085 : Erdos1011Row := ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1088 : Erdos1011Row := ⟨[(36, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1089 : Erdos1011Row := ⟨[(37, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1090 : Erdos1011Row := ⟨[(38, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1095 : Erdos1011Row := ⟨[(68, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1096 : Erdos1011Row := ⟨[(78, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1100 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1101 : Erdos1011Row := ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1104 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1109 : Erdos1011Row := ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1085,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1088,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1089,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1090,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1095,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1096,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1098,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1099,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1100,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1101,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1104,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1109]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1085, 1088, 1089, 1090, 1095, 1096, 1098, 1099, 1100, 1101, 1104, 1109] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1085_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1085 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1085_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1088_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1088 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1088_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1089_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1089 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1089_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1090_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1090 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1090_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1095_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1095 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1095_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1096_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1096 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1096_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1098_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1098 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1098_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1099_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1099 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1099_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1100_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1100 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1100_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1101_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1101 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1101_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1104_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1104 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1104_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1109_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1109 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1109_sub
end ProofLab.Erdos1011N41
