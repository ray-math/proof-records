import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1212 : Erdos1011Row := ⟨[(49, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1213 : Erdos1011Row := ⟨[(59, (1 : Int)), (660, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1215 : Erdos1011Row := ⟨[(14, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1216 : Erdos1011Row := ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1218 : Erdos1011Row := ⟨[(45, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1219 : Erdos1011Row := ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1220 : Erdos1011Row := ⟨[(59, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1224 : Erdos1011Row := ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1225 : Erdos1011Row := ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1226 : Erdos1011Row := ⟨[(49, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1227 : Erdos1011Row := ⟨[(59, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1228 : Erdos1011Row := ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk48 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1212,n41SharedS10A6L5StarR127J101T3Kind0Row1213,n41SharedS10A6L5StarR127J101T3Kind0Row1215,n41SharedS10A6L5StarR127J101T3Kind0Row1216,n41SharedS10A6L5StarR127J101T3Kind0Row1218,n41SharedS10A6L5StarR127J101T3Kind0Row1219,n41SharedS10A6L5StarR127J101T3Kind0Row1220,n41SharedS10A6L5StarR127J101T3Kind0Row1224,n41SharedS10A6L5StarR127J101T3Kind0Row1225,n41SharedS10A6L5StarR127J101T3Kind0Row1226,n41SharedS10A6L5StarR127J101T3Kind0Row1227,n41SharedS10A6L5StarR127J101T3Kind0Row1228]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk48_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1212, 1213, 1215, 1216, 1218, 1219, 1220, 1224, 1225, 1226, 1227, 1228] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk48, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk48_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1212_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1212 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1212_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1213_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1213 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1213_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1215_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1215 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1215_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1216_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1216 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1216_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1218_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1218 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1218_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1219_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1219 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1219_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1220_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1220 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1220_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1224_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1224 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1224_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1225_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1225 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1225_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1226_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1226 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1226_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1227_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1227 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1227_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1228_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1228 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1228_sub
end ProofLab.Erdos1011N41
