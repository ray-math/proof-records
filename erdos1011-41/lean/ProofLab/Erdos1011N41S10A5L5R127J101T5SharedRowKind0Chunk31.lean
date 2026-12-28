import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1272 : Erdos1011Row := ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1278 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1279 : Erdos1011Row := ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1283 : Erdos1011Row := ⟨[(49, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1286 : Erdos1011Row := ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1288 : Erdos1011Row := ⟨[(14, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1289 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1290 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1296 : Erdos1011Row := ⟨[(59, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1297 : Erdos1011Row := ⟨[(69, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1302 : Erdos1011Row := ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1305 : Erdos1011Row := ⟨[(49, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk31 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1272,n41SharedS10A5L5R127J101T5Kind0Row1278,n41SharedS10A5L5R127J101T5Kind0Row1279,n41SharedS10A5L5R127J101T5Kind0Row1283,n41SharedS10A5L5R127J101T5Kind0Row1286,n41SharedS10A5L5R127J101T5Kind0Row1288,n41SharedS10A5L5R127J101T5Kind0Row1289,n41SharedS10A5L5R127J101T5Kind0Row1290,n41SharedS10A5L5R127J101T5Kind0Row1296,n41SharedS10A5L5R127J101T5Kind0Row1297,n41SharedS10A5L5R127J101T5Kind0Row1302,n41SharedS10A5L5R127J101T5Kind0Row1305]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk31_eq : n41SharedS10A5L5R127J101T5Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1272, 1278, 1279, 1283, 1286, 1288, 1289, 1290, 1296, 1297, 1302, 1305] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk31_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk31, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk31_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1272_sub : n41SharedS10A5L5R127J101T5Kind0Row1272 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1272_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1278_sub : n41SharedS10A5L5R127J101T5Kind0Row1278 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1278_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1279_sub : n41SharedS10A5L5R127J101T5Kind0Row1279 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1279_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1283_sub : n41SharedS10A5L5R127J101T5Kind0Row1283 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1283_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1286_sub : n41SharedS10A5L5R127J101T5Kind0Row1286 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1286_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1288_sub : n41SharedS10A5L5R127J101T5Kind0Row1288 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1288_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1289_sub : n41SharedS10A5L5R127J101T5Kind0Row1289 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1289_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1290_sub : n41SharedS10A5L5R127J101T5Kind0Row1290 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1290_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1296_sub : n41SharedS10A5L5R127J101T5Kind0Row1296 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1296_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1297_sub : n41SharedS10A5L5R127J101T5Kind0Row1297 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1297_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1302_sub : n41SharedS10A5L5R127J101T5Kind0Row1302 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1302_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1305_sub : n41SharedS10A5L5R127J101T5Kind0Row1305 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1305_sub
end ProofLab.Erdos1011N41
