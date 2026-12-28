import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1043 : Erdos1011Row := ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1046 : Erdos1011Row := ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1049 : Erdos1011Row := ⟨[(57, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1050 : Erdos1011Row := ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1051 : Erdos1011Row := ⟨[(67, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1052 : Erdos1011Row := ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1055 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1056 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1060 : Erdos1011Row := ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1061 : Erdos1011Row := ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1062 : Erdos1011Row := ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1043,n41SharedS10A6L5StarR127J101T3Kind0Row1046,n41SharedS10A6L5StarR127J101T3Kind0Row1047,n41SharedS10A6L5StarR127J101T3Kind0Row1049,n41SharedS10A6L5StarR127J101T3Kind0Row1050,n41SharedS10A6L5StarR127J101T3Kind0Row1051,n41SharedS10A6L5StarR127J101T3Kind0Row1052,n41SharedS10A6L5StarR127J101T3Kind0Row1055,n41SharedS10A6L5StarR127J101T3Kind0Row1056,n41SharedS10A6L5StarR127J101T3Kind0Row1060,n41SharedS10A6L5StarR127J101T3Kind0Row1061,n41SharedS10A6L5StarR127J101T3Kind0Row1062]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk41_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1043, 1046, 1047, 1049, 1050, 1051, 1052, 1055, 1056, 1060, 1061, 1062] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk41, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1043_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1043 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1043_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1046_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1046 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1046_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1047_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1047 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1047_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1049_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1049 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1049_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1050_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1050 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1050_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1051_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1051 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1051_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1052_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1052 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1052_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1055_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1055 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1055_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1056_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1056 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1056_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1060_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1060 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1060_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1061_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1061 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1061_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1062_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1062 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1062_sub
end ProofLab.Erdos1011N41
