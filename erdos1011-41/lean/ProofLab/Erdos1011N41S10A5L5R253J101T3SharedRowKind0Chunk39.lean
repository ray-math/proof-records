import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1129 : Erdos1011Row := ⟨[(9, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1130 : Erdos1011Row := ⟨[(35, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1132 : Erdos1011Row := ⟨[(59, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1135 : Erdos1011Row := ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1137 : Erdos1011Row := ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1139 : Erdos1011Row := ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1142 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1143 : Erdos1011Row := ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1145 : Erdos1011Row := ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1146 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1148 : Erdos1011Row := ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1150 : Erdos1011Row := ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk39 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1129,n41SharedS10A5L5R253J101T3Kind0Row1130,n41SharedS10A5L5R253J101T3Kind0Row1132,n41SharedS10A5L5R253J101T3Kind0Row1135,n41SharedS10A5L5R253J101T3Kind0Row1137,n41SharedS10A5L5R253J101T3Kind0Row1139,n41SharedS10A5L5R253J101T3Kind0Row1142,n41SharedS10A5L5R253J101T3Kind0Row1143,n41SharedS10A5L5R253J101T3Kind0Row1145,n41SharedS10A5L5R253J101T3Kind0Row1146,n41SharedS10A5L5R253J101T3Kind0Row1148,n41SharedS10A5L5R253J101T3Kind0Row1150]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk39_eq : n41SharedS10A5L5R253J101T3Kind0Chunk39 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1129, 1130, 1132, 1135, 1137, 1139, 1142, 1143, 1145, 1146, 1148, 1150] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk39_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk39, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk39_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1129_sub : n41SharedS10A5L5R253J101T3Kind0Row1129 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1129_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1130_sub : n41SharedS10A5L5R253J101T3Kind0Row1130 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1130_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1132_sub : n41SharedS10A5L5R253J101T3Kind0Row1132 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1132_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1135_sub : n41SharedS10A5L5R253J101T3Kind0Row1135 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1135_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1137_sub : n41SharedS10A5L5R253J101T3Kind0Row1137 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1137_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1139_sub : n41SharedS10A5L5R253J101T3Kind0Row1139 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1139_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1142_sub : n41SharedS10A5L5R253J101T3Kind0Row1142 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1142_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1143_sub : n41SharedS10A5L5R253J101T3Kind0Row1143 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1143_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1145_sub : n41SharedS10A5L5R253J101T3Kind0Row1145 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1145_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1146_sub : n41SharedS10A5L5R253J101T3Kind0Row1146 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1146_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1148_sub : n41SharedS10A5L5R253J101T3Kind0Row1148 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1148_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1150_sub : n41SharedS10A5L5R253J101T3Kind0Row1150 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk39_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1150_sub
end ProofLab.Erdos1011N41
