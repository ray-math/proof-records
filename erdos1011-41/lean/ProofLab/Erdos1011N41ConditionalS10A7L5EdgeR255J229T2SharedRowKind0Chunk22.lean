import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1104 : Erdos1011Row := ⟨[(45, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1105 : Erdos1011Row := ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1106 : Erdos1011Row := ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1107 : Erdos1011Row := ⟨[(48, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1120 : Erdos1011Row := ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1121 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1133 : Erdos1011Row := ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1134 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1135 : Erdos1011Row := ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1136 : Erdos1011Row := ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1137 : Erdos1011Row := ⟨[(617, (1 : Int)), (2, (-1 : Int)), (9, (-1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1139 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1104,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1105,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1106,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1107,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1120,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1121,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1133,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1134,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1135,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1136,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1137,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1139]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1104, 1105, 1106, 1107, 1120, 1121, 1133, 1134, 1135, 1136, 1137, 1139] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1104_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1104 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1104_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1105_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1105 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1105_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1106_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1106 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1106_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1107_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1107 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1107_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1120_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1120 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1120_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1121_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1121 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1121_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1133_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1133 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1133_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1134_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1134 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1134_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1135_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1135 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1135_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1136_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1136 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1136_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1137_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1137 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1137_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1139_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1139 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1139_sub
end ProofLab.Erdos1011N41
