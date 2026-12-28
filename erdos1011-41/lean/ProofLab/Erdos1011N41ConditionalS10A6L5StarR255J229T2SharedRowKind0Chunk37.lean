import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1136 : Erdos1011Row := ⟨[(58, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1138 : Erdos1011Row := ⟨[(68, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1139 : Erdos1011Row := ⟨[(78, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1141 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1142 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1143 : Erdos1011Row := ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1144 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1145 : Erdos1011Row := ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1146 : Erdos1011Row := ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1149 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1150 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1151 : Erdos1011Row := ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1136,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1138,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1139,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1141,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1142,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1143,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1144,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1145,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1146,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1149,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1150,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1151]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1136, 1138, 1139, 1141, 1142, 1143, 1144, 1145, 1146, 1149, 1150, 1151] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1136_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1136 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1136_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1138_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1138 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1138_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1139_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1139 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1139_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1141_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1141 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1141_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1142_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1142 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1142_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1143_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1143 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1143_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1144_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1144 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1144_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1145_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1145 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1145_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1146_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1146 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1146_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1149_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1149 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1149_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1150_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1150 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1150_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1151_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1151 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1151_sub
end ProofLab.Erdos1011N41
