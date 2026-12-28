import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row129 : Erdos1011Row := ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row130 : Erdos1011Row := ⟨[(57, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row131 : Erdos1011Row := ⟨[(57, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row132 : Erdos1011Row := ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row133 : Erdos1011Row := ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row134 : Erdos1011Row := ⟨[(58, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row135 : Erdos1011Row := ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row136 : Erdos1011Row := ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row137 : Erdos1011Row := ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row138 : Erdos1011Row := ⟨[(67, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row139 : Erdos1011Row := ⟨[(68, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row140 : Erdos1011Row := ⟨[(69, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row129,n41SharedS10A6L5StarR127J101T3Kind0Row130,n41SharedS10A6L5StarR127J101T3Kind0Row131,n41SharedS10A6L5StarR127J101T3Kind0Row132,n41SharedS10A6L5StarR127J101T3Kind0Row133,n41SharedS10A6L5StarR127J101T3Kind0Row134,n41SharedS10A6L5StarR127J101T3Kind0Row135,n41SharedS10A6L5StarR127J101T3Kind0Row136,n41SharedS10A6L5StarR127J101T3Kind0Row137,n41SharedS10A6L5StarR127J101T3Kind0Row138,n41SharedS10A6L5StarR127J101T3Kind0Row139,n41SharedS10A6L5StarR127J101T3Kind0Row140]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk5_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row129_sub : n41SharedS10A6L5StarR127J101T3Kind0Row129 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row129_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row130_sub : n41SharedS10A6L5StarR127J101T3Kind0Row130 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row130_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row131_sub : n41SharedS10A6L5StarR127J101T3Kind0Row131 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row131_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row132_sub : n41SharedS10A6L5StarR127J101T3Kind0Row132 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row132_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row133_sub : n41SharedS10A6L5StarR127J101T3Kind0Row133 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row133_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row134_sub : n41SharedS10A6L5StarR127J101T3Kind0Row134 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row134_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row135_sub : n41SharedS10A6L5StarR127J101T3Kind0Row135 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row135_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row136_sub : n41SharedS10A6L5StarR127J101T3Kind0Row136 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row136_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row137_sub : n41SharedS10A6L5StarR127J101T3Kind0Row137 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row137_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row138_sub : n41SharedS10A6L5StarR127J101T3Kind0Row138 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row138_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row139_sub : n41SharedS10A6L5StarR127J101T3Kind0Row139 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row139_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row140_sub : n41SharedS10A6L5StarR127J101T3Kind0Row140 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row140_sub
end ProofLab.Erdos1011N41
