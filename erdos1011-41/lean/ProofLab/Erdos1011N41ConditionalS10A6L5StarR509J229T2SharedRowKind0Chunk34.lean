import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1129 : Erdos1011Row := ⟨[(28, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1130 : Erdos1011Row := ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1131 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1132 : Erdos1011Row := ⟨[(47, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1133 : Erdos1011Row := ⟨[(48, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1136 : Erdos1011Row := ⟨[(58, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1138 : Erdos1011Row := ⟨[(68, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1139 : Erdos1011Row := ⟨[(78, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1141 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1142 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1143 : Erdos1011Row := ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1144 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1129,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1130,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1131,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1132,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1133,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1136,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1138,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1139,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1141,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1142,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1143,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1144]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1129, 1130, 1131, 1132, 1133, 1136, 1138, 1139, 1141, 1142, 1143, 1144] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1129_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1129 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1129_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1130_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1130 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1130_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1131_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1131 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1131_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1132_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1132 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1132_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1133_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1133 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1133_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1136_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1136 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1136_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1138_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1138 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1138_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1139_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1139 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1139_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1141_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1141 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1141_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1142_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1142 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1142_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1143_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1143 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1143_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1144_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1144 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk34_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1144_sub
end ProofLab.Erdos1011N41
