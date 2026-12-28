import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1114 : Erdos1011Row := ⟨[(59, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1115 : Erdos1011Row := ⟨[(649, (1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (9, (-1 : Int)), (25, (-1 : Int)), (29, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1118 : Erdos1011Row := ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1120 : Erdos1011Row := ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1121 : Erdos1011Row := ⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1122 : Erdos1011Row := ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1123 : Erdos1011Row := ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1124 : Erdos1011Row := ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1125 : Erdos1011Row := ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1127 : Erdos1011Row := ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1129 : Erdos1011Row := ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1130 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1114,n41SharedS10A5L5R127J101T3Kind0Row1115,n41SharedS10A5L5R127J101T3Kind0Row1118,n41SharedS10A5L5R127J101T3Kind0Row1120,n41SharedS10A5L5R127J101T3Kind0Row1121,n41SharedS10A5L5R127J101T3Kind0Row1122,n41SharedS10A5L5R127J101T3Kind0Row1123,n41SharedS10A5L5R127J101T3Kind0Row1124,n41SharedS10A5L5R127J101T3Kind0Row1125,n41SharedS10A5L5R127J101T3Kind0Row1127,n41SharedS10A5L5R127J101T3Kind0Row1129,n41SharedS10A5L5R127J101T3Kind0Row1130]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk47_eq : n41SharedS10A5L5R127J101T3Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1114, 1115, 1118, 1120, 1121, 1122, 1123, 1124, 1125, 1127, 1129, 1130] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk47, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1114_sub : n41SharedS10A5L5R127J101T3Kind0Row1114 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1114_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1115_sub : n41SharedS10A5L5R127J101T3Kind0Row1115 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1115_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1118_sub : n41SharedS10A5L5R127J101T3Kind0Row1118 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1118_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1120_sub : n41SharedS10A5L5R127J101T3Kind0Row1120 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1120_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1121_sub : n41SharedS10A5L5R127J101T3Kind0Row1121 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1121_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1122_sub : n41SharedS10A5L5R127J101T3Kind0Row1122 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1122_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1123_sub : n41SharedS10A5L5R127J101T3Kind0Row1123 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1123_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1124_sub : n41SharedS10A5L5R127J101T3Kind0Row1124 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1124_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1125_sub : n41SharedS10A5L5R127J101T3Kind0Row1125 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1125_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1127_sub : n41SharedS10A5L5R127J101T3Kind0Row1127 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1127_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1129_sub : n41SharedS10A5L5R127J101T3Kind0Row1129 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1129_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1130_sub : n41SharedS10A5L5R127J101T3Kind0Row1130 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1130_sub
end ProofLab.Erdos1011N41
