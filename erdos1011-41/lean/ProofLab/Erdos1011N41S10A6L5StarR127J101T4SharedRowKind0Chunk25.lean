import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1046 : Erdos1011Row := ⟨[(27, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1047 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1049 : Erdos1011Row := ⟨[(57, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1050 : Erdos1011Row := ⟨[(58, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1051 : Erdos1011Row := ⟨[(67, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1052 : Erdos1011Row := ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1053 : Erdos1011Row := ⟨[(78, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1055 : Erdos1011Row := ⟨[(35, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1056 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1066 : Erdos1011Row := ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1071 : Erdos1011Row := ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1072 : Erdos1011Row := ⟨[(36, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1046,n41SharedS10A6L5StarR127J101T4Kind0Row1047,n41SharedS10A6L5StarR127J101T4Kind0Row1049,n41SharedS10A6L5StarR127J101T4Kind0Row1050,n41SharedS10A6L5StarR127J101T4Kind0Row1051,n41SharedS10A6L5StarR127J101T4Kind0Row1052,n41SharedS10A6L5StarR127J101T4Kind0Row1053,n41SharedS10A6L5StarR127J101T4Kind0Row1055,n41SharedS10A6L5StarR127J101T4Kind0Row1056,n41SharedS10A6L5StarR127J101T4Kind0Row1066,n41SharedS10A6L5StarR127J101T4Kind0Row1071,n41SharedS10A6L5StarR127J101T4Kind0Row1072]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk25_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1046, 1047, 1049, 1050, 1051, 1052, 1053, 1055, 1056, 1066, 1071, 1072] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk25, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1046_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1046 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1046_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1047_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1047 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1047_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1049_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1049 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1049_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1050_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1050 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1050_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1051_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1051 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1051_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1052_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1052 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1052_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1053_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1053 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1053_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1055_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1055 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1055_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1056_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1056 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1056_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1066_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1066 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1066_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1071_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1071 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1071_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1072_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1072 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1072_sub
end ProofLab.Erdos1011N41
