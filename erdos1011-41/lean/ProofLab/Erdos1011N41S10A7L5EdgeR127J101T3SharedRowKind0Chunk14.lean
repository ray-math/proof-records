import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1244 : Erdos1011Row := ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1246 : Erdos1011Row := ⟨[(9, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1247 : Erdos1011Row := ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1252 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1262 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1263 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1282 : Erdos1011Row := ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1304 : Erdos1011Row := ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1307 : Erdos1011Row := ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1319 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1324 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1331 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row1244,n41SharedS10A7L5EdgeR127J101T3Kind0Row1246,n41SharedS10A7L5EdgeR127J101T3Kind0Row1247,n41SharedS10A7L5EdgeR127J101T3Kind0Row1252,n41SharedS10A7L5EdgeR127J101T3Kind0Row1262,n41SharedS10A7L5EdgeR127J101T3Kind0Row1263,n41SharedS10A7L5EdgeR127J101T3Kind0Row1282,n41SharedS10A7L5EdgeR127J101T3Kind0Row1304,n41SharedS10A7L5EdgeR127J101T3Kind0Row1307,n41SharedS10A7L5EdgeR127J101T3Kind0Row1319,n41SharedS10A7L5EdgeR127J101T3Kind0Row1324,n41SharedS10A7L5EdgeR127J101T3Kind0Row1331]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [1244, 1246, 1247, 1252, 1262, 1263, 1282, 1304, 1307, 1319, 1324, 1331] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1244_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1244 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1244_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1246_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1246 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1246_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1247_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1247 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1247_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1252_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1252 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1252_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1262_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1262 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1262_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1263_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1263 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1263_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1282_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1282 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1282_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1304_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1304 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1304_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1307_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1307 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1307_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1319_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1319 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1319_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1324_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1324 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1324_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1331_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1331 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1331_sub
end ProofLab.Erdos1011N41
