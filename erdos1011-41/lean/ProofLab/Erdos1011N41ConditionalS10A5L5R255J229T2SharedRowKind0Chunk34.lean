import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1083 : Erdos1011Row := ⟨[(621, (1 : Int)), (3, (-1 : Int)), (9, (-1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1084 : Erdos1011Row := ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1085 : Erdos1011Row := ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1089 : Erdos1011Row := ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1092 : Erdos1011Row := ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1093 : Erdos1011Row := ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1094 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1095 : Erdos1011Row := ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1096 : Erdos1011Row := ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1099 : Erdos1011Row := ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1101 : Erdos1011Row := ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1102 : Erdos1011Row := ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1083,n41SharedConditionalS10A5L5R255J229T2Kind0Row1084,n41SharedConditionalS10A5L5R255J229T2Kind0Row1085,n41SharedConditionalS10A5L5R255J229T2Kind0Row1089,n41SharedConditionalS10A5L5R255J229T2Kind0Row1092,n41SharedConditionalS10A5L5R255J229T2Kind0Row1093,n41SharedConditionalS10A5L5R255J229T2Kind0Row1094,n41SharedConditionalS10A5L5R255J229T2Kind0Row1095,n41SharedConditionalS10A5L5R255J229T2Kind0Row1096,n41SharedConditionalS10A5L5R255J229T2Kind0Row1099,n41SharedConditionalS10A5L5R255J229T2Kind0Row1101,n41SharedConditionalS10A5L5R255J229T2Kind0Row1102]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1083, 1084, 1085, 1089, 1092, 1093, 1094, 1095, 1096, 1099, 1101, 1102] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1083_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1083 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1083_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1084_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1084 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1084_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1085_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1085 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1085_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1089_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1089 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1089_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1092_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1092 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1092_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1093_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1093 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1093_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1094_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1094 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1094_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1095_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1095 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1095_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1096_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1096 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1096_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1099_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1099 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1099_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1101_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1101 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1101_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1102_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1102 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1102_sub
end ProofLab.Erdos1011N41
