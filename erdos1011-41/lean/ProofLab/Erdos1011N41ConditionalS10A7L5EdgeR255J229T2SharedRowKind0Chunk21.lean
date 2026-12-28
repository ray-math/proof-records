import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1073 : Erdos1011Row := ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1074 : Erdos1011Row := ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1075 : Erdos1011Row := ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1078 : Erdos1011Row := ⟨[(36, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1079 : Erdos1011Row := ⟨[(37, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1080 : Erdos1011Row := ⟨[(38, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1088 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1089 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1099 : Erdos1011Row := ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1100 : Erdos1011Row := ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1101 : Erdos1011Row := ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1102 : Erdos1011Row := ⟨[(17, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1073,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1074,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1075,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1078,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1079,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1080,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1088,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1089,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1099,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1100,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1101,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1102]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1073, 1074, 1075, 1078, 1079, 1080, 1088, 1089, 1099, 1100, 1101, 1102] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1073_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1073 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1073_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1074_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1074 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1074_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1075_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1075 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1075_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1078_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1078 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1078_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1079_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1079 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1079_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1080_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1080 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1080_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1088_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1088 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1088_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1089_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1089 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1089_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1099_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1099 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1099_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1100_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1100 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1100_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1101_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1101 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1101_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1102_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1102 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1102_sub
end ProofLab.Erdos1011N41
