import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1129 : Erdos1011Row := ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1130 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1131 : Erdos1011Row := ⟨[(39, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1132 : Erdos1011Row := ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1135 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1137 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1138 : Erdos1011Row := ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1139 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1140 : Erdos1011Row := ⟨[(660, (1 : Int)), (45, (-1 : Int)), (49, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1141 : Erdos1011Row := ⟨[(45, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1142 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1143 : Erdos1011Row := ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk40 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1129,n41SharedS10A5L5R127J101T2Kind0Row1130,n41SharedS10A5L5R127J101T2Kind0Row1131,n41SharedS10A5L5R127J101T2Kind0Row1132,n41SharedS10A5L5R127J101T2Kind0Row1135,n41SharedS10A5L5R127J101T2Kind0Row1137,n41SharedS10A5L5R127J101T2Kind0Row1138,n41SharedS10A5L5R127J101T2Kind0Row1139,n41SharedS10A5L5R127J101T2Kind0Row1140,n41SharedS10A5L5R127J101T2Kind0Row1141,n41SharedS10A5L5R127J101T2Kind0Row1142,n41SharedS10A5L5R127J101T2Kind0Row1143]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk40_eq : n41SharedS10A5L5R127J101T2Kind0Chunk40 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1129, 1130, 1131, 1132, 1135, 1137, 1138, 1139, 1140, 1141, 1142, 1143] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk40_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk40, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk40_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1129_sub : n41SharedS10A5L5R127J101T2Kind0Row1129 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1129_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1130_sub : n41SharedS10A5L5R127J101T2Kind0Row1130 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1130_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1131_sub : n41SharedS10A5L5R127J101T2Kind0Row1131 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1131_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1132_sub : n41SharedS10A5L5R127J101T2Kind0Row1132 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1132_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1135_sub : n41SharedS10A5L5R127J101T2Kind0Row1135 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1135_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1137_sub : n41SharedS10A5L5R127J101T2Kind0Row1137 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1137_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1138_sub : n41SharedS10A5L5R127J101T2Kind0Row1138 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1138_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1139_sub : n41SharedS10A5L5R127J101T2Kind0Row1139 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1139_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1140_sub : n41SharedS10A5L5R127J101T2Kind0Row1140 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1140_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1141_sub : n41SharedS10A5L5R127J101T2Kind0Row1141 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1141_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1142_sub : n41SharedS10A5L5R127J101T2Kind0Row1142 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1142_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1143_sub : n41SharedS10A5L5R127J101T2Kind0Row1143 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk40_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1143_sub
end ProofLab.Erdos1011N41
