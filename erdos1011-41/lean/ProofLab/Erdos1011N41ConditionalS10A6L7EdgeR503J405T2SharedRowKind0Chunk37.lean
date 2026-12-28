import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1125 : Erdos1011Row := ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1128 : Erdos1011Row := ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1130 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1131 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1137 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1138 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1141 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1142 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1143 : Erdos1011Row := ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1148 : Erdos1011Row := ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1149 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1153 : Erdos1011Row := ⟨[(26, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1125,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1128,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1130,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1131,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1137,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1138,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1141,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1142,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1143,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1148,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1149,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1153]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1125, 1128, 1130, 1131, 1137, 1138, 1141, 1142, 1143, 1148, 1149, 1153] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1125_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1125 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1125_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1128_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1128 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1128_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1130_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1130 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1130_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1131_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1131 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1131_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1137_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1137 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1137_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1138_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1138 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1138_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1141_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1141 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1141_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1142_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1142 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1142_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1143_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1143 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1143_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1148_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1148 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1148_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1149_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1149 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1149_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1153_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1153 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk37_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1153_sub
end ProofLab.Erdos1011N41
