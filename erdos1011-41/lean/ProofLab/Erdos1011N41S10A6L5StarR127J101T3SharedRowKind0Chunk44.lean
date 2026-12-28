import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1116 : Erdos1011Row := ⟨[(47, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1119 : Erdos1011Row := ⟨[(57, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1121 : Erdos1011Row := ⟨[(67, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1128 : Erdos1011Row := ⟨[(27, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1129 : Erdos1011Row := ⟨[(28, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1130 : Erdos1011Row := ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1131 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1132 : Erdos1011Row := ⟨[(47, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1133 : Erdos1011Row := ⟨[(48, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1135 : Erdos1011Row := ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1136 : Erdos1011Row := ⟨[(58, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1137 : Erdos1011Row := ⟨[(67, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk44 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1116,n41SharedS10A6L5StarR127J101T3Kind0Row1119,n41SharedS10A6L5StarR127J101T3Kind0Row1121,n41SharedS10A6L5StarR127J101T3Kind0Row1128,n41SharedS10A6L5StarR127J101T3Kind0Row1129,n41SharedS10A6L5StarR127J101T3Kind0Row1130,n41SharedS10A6L5StarR127J101T3Kind0Row1131,n41SharedS10A6L5StarR127J101T3Kind0Row1132,n41SharedS10A6L5StarR127J101T3Kind0Row1133,n41SharedS10A6L5StarR127J101T3Kind0Row1135,n41SharedS10A6L5StarR127J101T3Kind0Row1136,n41SharedS10A6L5StarR127J101T3Kind0Row1137]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk44_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1116, 1119, 1121, 1128, 1129, 1130, 1131, 1132, 1133, 1135, 1136, 1137] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk44, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk44_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1116_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1116 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1116_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1119_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1119 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1119_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1121_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1121 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1121_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1128_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1128 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1128_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1129_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1129 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1129_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1130_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1130_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1131_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1131 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1131_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1132_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1132 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1132_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1133_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1133 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1133_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1135_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1135 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1135_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1136_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1136 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1136_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1137_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1137 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1137_sub
end ProofLab.Erdos1011N41
