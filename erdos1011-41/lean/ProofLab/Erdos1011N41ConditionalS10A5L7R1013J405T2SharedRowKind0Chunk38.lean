import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R1013J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1093 : Erdos1011Row := ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1096 : Erdos1011Row := ⟨[(38, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1098 : Erdos1011Row := ⟨[(58, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1100 : Erdos1011Row := ⟨[(89, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1102 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1103 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1104 : Erdos1011Row := ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1107 : Erdos1011Row := ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1109 : Erdos1011Row := ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1110 : Erdos1011Row := ⟨[(69, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1111 : Erdos1011Row := ⟨[(89, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R1013J405T2Kind0Row1113 : Erdos1011Row := ⟨[(26, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38 : List Erdos1011Row := [n41SharedConditionalS10A5L7R1013J405T2Kind0Row1093,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1096,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1098,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1100,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1102,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1103,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1104,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1107,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1109,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1110,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1111,n41SharedConditionalS10A5L7R1013J405T2Kind0Row1113]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_eq : n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 2) [1093, 1096, 1098, 1100, 1102, 1103, 1104, 1107, 1109, 1110, 1111, 1113] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub : ∀ r ∈ n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38, r ∈ n41ConditionalR1013Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_eq] at hr
  unfold n41ConditionalR1013Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1093_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1093 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1093_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1096_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1096 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1096_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1098_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1098 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1098_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1100_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1100 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1100_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1102_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1102 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1102_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1103_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1103 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1103_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1104_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1104 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1104_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1107_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1107 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1107_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1109_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1109 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1109_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1110_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1110 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1110_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1111_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1111 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1111_sub
theorem n41SharedConditionalS10A5L7R1013J405T2Kind0Row1113_sub : n41SharedConditionalS10A5L7R1013J405T2Kind0Row1113 ∈ n41ConditionalR1013Rows := by
  apply n41SharedConditionalS10A5L7R1013J405T2Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R1013J405T2Kind0Row1113_sub
end ProofLab.Erdos1011N41
