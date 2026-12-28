import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1073 : Erdos1011Row := ⟨[(37, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1077 : Erdos1011Row := ⟨[(58, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1079 : Erdos1011Row := ⟨[(68, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1080 : Erdos1011Row := ⟨[(78, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1083 : Erdos1011Row := ⟨[(15, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1084 : Erdos1011Row := ⟨[(16, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1085 : Erdos1011Row := ⟨[(17, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1093 : Erdos1011Row := ⟨[(58, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1095 : Erdos1011Row := ⟨[(68, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1096 : Erdos1011Row := ⟨[(78, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1073,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1077,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1079,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1080,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1083,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1084,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1085,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1093,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1095,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1096,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1098,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1099]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1073, 1077, 1079, 1080, 1083, 1084, 1085, 1093, 1095, 1096, 1098, 1099] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1073_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1073 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1073_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1077_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1077 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1077_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1079_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1079 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1079_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1080_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1080 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1080_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1083_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1083 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1083_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1084_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1084 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1084_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1085_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1085 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1085_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1093_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1093 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1093_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1095_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1095 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1095_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1096_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1096 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1096_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1098_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1098 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1098_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1099_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1099 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk32_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1099_sub
end ProofLab.Erdos1011N41
