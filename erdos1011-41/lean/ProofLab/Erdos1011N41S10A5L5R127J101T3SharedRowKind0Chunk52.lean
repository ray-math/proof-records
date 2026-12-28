import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1211 : Erdos1011Row := ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1212 : Erdos1011Row := ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1213 : Erdos1011Row := ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1214 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1217 : Erdos1011Row := ⟨[(59, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1218 : Erdos1011Row := ⟨[(69, (1 : Int)), (708, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1222 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1224 : Erdos1011Row := ⟨[(59, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1225 : Erdos1011Row := ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1227 : Erdos1011Row := ⟨[(15, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1228 : Erdos1011Row := ⟨[(16, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1231 : Erdos1011Row := ⟨[(59, (1 : Int)), (710, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1211,n41SharedS10A5L5R127J101T3Kind0Row1212,n41SharedS10A5L5R127J101T3Kind0Row1213,n41SharedS10A5L5R127J101T3Kind0Row1214,n41SharedS10A5L5R127J101T3Kind0Row1217,n41SharedS10A5L5R127J101T3Kind0Row1218,n41SharedS10A5L5R127J101T3Kind0Row1222,n41SharedS10A5L5R127J101T3Kind0Row1224,n41SharedS10A5L5R127J101T3Kind0Row1225,n41SharedS10A5L5R127J101T3Kind0Row1227,n41SharedS10A5L5R127J101T3Kind0Row1228,n41SharedS10A5L5R127J101T3Kind0Row1231]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk52_eq : n41SharedS10A5L5R127J101T3Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1211, 1212, 1213, 1214, 1217, 1218, 1222, 1224, 1225, 1227, 1228, 1231] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk52, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1211_sub : n41SharedS10A5L5R127J101T3Kind0Row1211 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1211_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1212_sub : n41SharedS10A5L5R127J101T3Kind0Row1212 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1212_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1213_sub : n41SharedS10A5L5R127J101T3Kind0Row1213 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1213_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1214_sub : n41SharedS10A5L5R127J101T3Kind0Row1214 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1214_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1217_sub : n41SharedS10A5L5R127J101T3Kind0Row1217 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1217_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1218_sub : n41SharedS10A5L5R127J101T3Kind0Row1218 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1218_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1222_sub : n41SharedS10A5L5R127J101T3Kind0Row1222 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1222_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1224_sub : n41SharedS10A5L5R127J101T3Kind0Row1224 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1224_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1225_sub : n41SharedS10A5L5R127J101T3Kind0Row1225 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1225_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1227_sub : n41SharedS10A5L5R127J101T3Kind0Row1227 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1227_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1228_sub : n41SharedS10A5L5R127J101T3Kind0Row1228 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1228_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1231_sub : n41SharedS10A5L5R127J101T3Kind0Row1231 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1231_sub
end ProofLab.Erdos1011N41
