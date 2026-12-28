import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1049 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1050 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1051 : Erdos1011Row := ⟨[(37, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1052 : Erdos1011Row := ⟨[(38, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1055 : Erdos1011Row := ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1057 : Erdos1011Row := ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1058 : Erdos1011Row := ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1059 : Erdos1011Row := ⟨[(596, (1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1060 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1061 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1062 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1063 : Erdos1011Row := ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1049,n41SharedConditionalS10A5L5R255J229T2Kind0Row1050,n41SharedConditionalS10A5L5R255J229T2Kind0Row1051,n41SharedConditionalS10A5L5R255J229T2Kind0Row1052,n41SharedConditionalS10A5L5R255J229T2Kind0Row1055,n41SharedConditionalS10A5L5R255J229T2Kind0Row1057,n41SharedConditionalS10A5L5R255J229T2Kind0Row1058,n41SharedConditionalS10A5L5R255J229T2Kind0Row1059,n41SharedConditionalS10A5L5R255J229T2Kind0Row1060,n41SharedConditionalS10A5L5R255J229T2Kind0Row1061,n41SharedConditionalS10A5L5R255J229T2Kind0Row1062,n41SharedConditionalS10A5L5R255J229T2Kind0Row1063]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1049, 1050, 1051, 1052, 1055, 1057, 1058, 1059, 1060, 1061, 1062, 1063] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1049_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1049 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1049_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1050_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1050 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1050_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1051_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1051 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1051_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1052_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1052 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1052_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1055_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1055 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1055_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1057_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1057 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1057_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1058_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1058 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1058_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1059_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1059 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1059_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1060_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1060 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1060_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1061_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1061 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1061_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1062_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1062 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1062_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1063_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1063 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1063_sub
end ProofLab.Erdos1011N41
