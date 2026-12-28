import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1120 : Erdos1011Row := ⟨[(58, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1121 : Erdos1011Row := ⟨[(67, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1128 : Erdos1011Row := ⟨[(27, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1129 : Erdos1011Row := ⟨[(28, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1130 : Erdos1011Row := ⟨[(45, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1131 : Erdos1011Row := ⟨[(46, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1132 : Erdos1011Row := ⟨[(47, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1133 : Erdos1011Row := ⟨[(48, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1135 : Erdos1011Row := ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1137 : Erdos1011Row := ⟨[(67, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1149 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1150 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk45 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1120,n41SharedS10A6L5StarR127J101T2Kind0Row1121,n41SharedS10A6L5StarR127J101T2Kind0Row1128,n41SharedS10A6L5StarR127J101T2Kind0Row1129,n41SharedS10A6L5StarR127J101T2Kind0Row1130,n41SharedS10A6L5StarR127J101T2Kind0Row1131,n41SharedS10A6L5StarR127J101T2Kind0Row1132,n41SharedS10A6L5StarR127J101T2Kind0Row1133,n41SharedS10A6L5StarR127J101T2Kind0Row1135,n41SharedS10A6L5StarR127J101T2Kind0Row1137,n41SharedS10A6L5StarR127J101T2Kind0Row1149,n41SharedS10A6L5StarR127J101T2Kind0Row1150]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk45_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1120, 1121, 1128, 1129, 1130, 1131, 1132, 1133, 1135, 1137, 1149, 1150] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk45, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk45_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1120_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1120 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1120_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1121_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1121 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1121_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1128_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1128 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1128_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1129_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1129 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1129_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1130_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1130_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1131_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1131 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1131_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1132_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1132 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1132_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1133_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1133 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1133_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1135_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1135 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1135_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1137_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1137 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1137_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1149_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1149 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1149_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1150_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1150 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1150_sub
end ProofLab.Erdos1011N41
