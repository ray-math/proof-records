import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1100 : Erdos1011Row := ⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1101 : Erdos1011Row := ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1102 : Erdos1011Row := ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1105 : Erdos1011Row := ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1108 : Erdos1011Row := ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1110 : Erdos1011Row := ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1118 : Erdos1011Row := ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1120 : Erdos1011Row := ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1121 : Erdos1011Row := ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1122 : Erdos1011Row := ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1123 : Erdos1011Row := ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1125 : Erdos1011Row := ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1100,n41SharedS10A5L5R127J101T5Kind0Row1101,n41SharedS10A5L5R127J101T5Kind0Row1102,n41SharedS10A5L5R127J101T5Kind0Row1105,n41SharedS10A5L5R127J101T5Kind0Row1108,n41SharedS10A5L5R127J101T5Kind0Row1110,n41SharedS10A5L5R127J101T5Kind0Row1118,n41SharedS10A5L5R127J101T5Kind0Row1120,n41SharedS10A5L5R127J101T5Kind0Row1121,n41SharedS10A5L5R127J101T5Kind0Row1122,n41SharedS10A5L5R127J101T5Kind0Row1123,n41SharedS10A5L5R127J101T5Kind0Row1125]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk25_eq : n41SharedS10A5L5R127J101T5Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1100, 1101, 1102, 1105, 1108, 1110, 1118, 1120, 1121, 1122, 1123, 1125] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk25, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1100_sub : n41SharedS10A5L5R127J101T5Kind0Row1100 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1100_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1101_sub : n41SharedS10A5L5R127J101T5Kind0Row1101 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1101_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1102_sub : n41SharedS10A5L5R127J101T5Kind0Row1102 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1102_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1105_sub : n41SharedS10A5L5R127J101T5Kind0Row1105 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1105_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1108_sub : n41SharedS10A5L5R127J101T5Kind0Row1108 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1108_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1110_sub : n41SharedS10A5L5R127J101T5Kind0Row1110 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1110_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1118_sub : n41SharedS10A5L5R127J101T5Kind0Row1118 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1118_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1120_sub : n41SharedS10A5L5R127J101T5Kind0Row1120 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1120_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1121_sub : n41SharedS10A5L5R127J101T5Kind0Row1121 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1121_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1122_sub : n41SharedS10A5L5R127J101T5Kind0Row1122 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1122_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1123_sub : n41SharedS10A5L5R127J101T5Kind0Row1123 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1123_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1125_sub : n41SharedS10A5L5R127J101T5Kind0Row1125 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1125_sub
end ProofLab.Erdos1011N41
