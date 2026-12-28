import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1094 : Erdos1011Row := ⟨[(67, (1 : Int)), (590, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1098 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1099 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1100 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1101 : Erdos1011Row := ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1103 : Erdos1011Row := ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1106 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1109 : Erdos1011Row := ⟨[(14, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1110 : Erdos1011Row := ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1111 : Erdos1011Row := ⟨[(16, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1114 : Erdos1011Row := ⟨[(45, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1115 : Erdos1011Row := ⟨[(46, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk43 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1094,n41SharedS10A6L5StarR127J101T3Kind0Row1098,n41SharedS10A6L5StarR127J101T3Kind0Row1099,n41SharedS10A6L5StarR127J101T3Kind0Row1100,n41SharedS10A6L5StarR127J101T3Kind0Row1101,n41SharedS10A6L5StarR127J101T3Kind0Row1103,n41SharedS10A6L5StarR127J101T3Kind0Row1106,n41SharedS10A6L5StarR127J101T3Kind0Row1109,n41SharedS10A6L5StarR127J101T3Kind0Row1110,n41SharedS10A6L5StarR127J101T3Kind0Row1111,n41SharedS10A6L5StarR127J101T3Kind0Row1114,n41SharedS10A6L5StarR127J101T3Kind0Row1115]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk43_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk43 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1094, 1098, 1099, 1100, 1101, 1103, 1106, 1109, 1110, 1111, 1114, 1115] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk43, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk43_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1094_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1094 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1094_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1098_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1098 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1098_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1099_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1099 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1099_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1100_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1100 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1100_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1101_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1101 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1101_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1103_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1103 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1103_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1106_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1106 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1106_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1109_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1109 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1109_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1110_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1110 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1110_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1111_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1111 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1111_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1114_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1114 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1114_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1115_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1115 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk43_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1115_sub
end ProofLab.Erdos1011N41
