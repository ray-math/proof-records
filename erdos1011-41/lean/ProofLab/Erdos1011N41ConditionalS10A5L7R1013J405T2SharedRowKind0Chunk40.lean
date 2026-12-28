import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1136 : Erdos1011Row := ⟨[(89, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1140 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1141 : Erdos1011Row := ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1142 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1143 : Erdos1011Row := ⟨[(89, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1145 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1147 : Erdos1011Row := ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1151 : Erdos1011Row := ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1152 : Erdos1011Row := ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1153 : Erdos1011Row := ⟨[(69, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1154 : Erdos1011Row := ⟨[(89, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1159 : Erdos1011Row := ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1136,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1140,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1141,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1142,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1143,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1145,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1147,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1151,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1152,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1153,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1154,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1159]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1136, 1140, 1141, 1142, 1143, 1145, 1147, 1151, 1152, 1153, 1154, 1159] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1136_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1136 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1136_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1140_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1140 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1140_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1141_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1141 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1141_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1142_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1142 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1142_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1143_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1143 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1143_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1145_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1145 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1145_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1147_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1147 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1147_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1151_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1151 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1151_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1152_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1152 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1152_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1153_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1153 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1153_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1154_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1154 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1154_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1159_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1159 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1159_sub
end ProofLab.Erdos1011N41
