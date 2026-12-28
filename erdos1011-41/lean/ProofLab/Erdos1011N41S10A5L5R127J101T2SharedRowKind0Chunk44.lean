import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1198 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1199 : Erdos1011Row := ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1200 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1202 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1203 : Erdos1011Row := ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1205 : Erdos1011Row := ⟨[(46, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1206 : Erdos1011Row := ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1207 : Erdos1011Row := ⟨[(69, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1211 : Erdos1011Row := ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1212 : Erdos1011Row := ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1213 : Erdos1011Row := ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1214 : Erdos1011Row := ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk44 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1198,n41SharedS10A5L5R127J101T2Kind0Row1199,n41SharedS10A5L5R127J101T2Kind0Row1200,n41SharedS10A5L5R127J101T2Kind0Row1202,n41SharedS10A5L5R127J101T2Kind0Row1203,n41SharedS10A5L5R127J101T2Kind0Row1205,n41SharedS10A5L5R127J101T2Kind0Row1206,n41SharedS10A5L5R127J101T2Kind0Row1207,n41SharedS10A5L5R127J101T2Kind0Row1211,n41SharedS10A5L5R127J101T2Kind0Row1212,n41SharedS10A5L5R127J101T2Kind0Row1213,n41SharedS10A5L5R127J101T2Kind0Row1214]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk44_eq : n41SharedS10A5L5R127J101T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1198, 1199, 1200, 1202, 1203, 1205, 1206, 1207, 1211, 1212, 1213, 1214] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk44_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk44, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk44_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1198_sub : n41SharedS10A5L5R127J101T2Kind0Row1198 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1198_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1199_sub : n41SharedS10A5L5R127J101T2Kind0Row1199 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1199_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1200_sub : n41SharedS10A5L5R127J101T2Kind0Row1200 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1200_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1202_sub : n41SharedS10A5L5R127J101T2Kind0Row1202 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1202_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1203_sub : n41SharedS10A5L5R127J101T2Kind0Row1203 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1203_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1205_sub : n41SharedS10A5L5R127J101T2Kind0Row1205 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1205_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1206_sub : n41SharedS10A5L5R127J101T2Kind0Row1206 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1206_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1207_sub : n41SharedS10A5L5R127J101T2Kind0Row1207 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1207_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1211_sub : n41SharedS10A5L5R127J101T2Kind0Row1211 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1211_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1212_sub : n41SharedS10A5L5R127J101T2Kind0Row1212 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1212_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1213_sub : n41SharedS10A5L5R127J101T2Kind0Row1213 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1213_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1214_sub : n41SharedS10A5L5R127J101T2Kind0Row1214 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1214_sub
end ProofLab.Erdos1011N41
