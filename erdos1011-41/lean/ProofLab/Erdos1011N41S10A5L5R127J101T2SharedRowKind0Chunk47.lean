import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1265 : Erdos1011Row := ⟨[(39, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1267 : Erdos1011Row := ⟨[(59, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1268 : Erdos1011Row := ⟨[(69, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1271 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1272 : Erdos1011Row := ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1274 : Erdos1011Row := ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1275 : Erdos1011Row := ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1276 : Erdos1011Row := ⟨[(39, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1278 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1279 : Erdos1011Row := ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1281 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk47 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1264,n41SharedS10A5L5R127J101T2Kind0Row1265,n41SharedS10A5L5R127J101T2Kind0Row1267,n41SharedS10A5L5R127J101T2Kind0Row1268,n41SharedS10A5L5R127J101T2Kind0Row1271,n41SharedS10A5L5R127J101T2Kind0Row1272,n41SharedS10A5L5R127J101T2Kind0Row1274,n41SharedS10A5L5R127J101T2Kind0Row1275,n41SharedS10A5L5R127J101T2Kind0Row1276,n41SharedS10A5L5R127J101T2Kind0Row1278,n41SharedS10A5L5R127J101T2Kind0Row1279,n41SharedS10A5L5R127J101T2Kind0Row1281]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk47_eq : n41SharedS10A5L5R127J101T2Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1264, 1265, 1267, 1268, 1271, 1272, 1274, 1275, 1276, 1278, 1279, 1281] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk47_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk47, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk47_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1264_sub : n41SharedS10A5L5R127J101T2Kind0Row1264 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1264_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1265_sub : n41SharedS10A5L5R127J101T2Kind0Row1265 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1265_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1267_sub : n41SharedS10A5L5R127J101T2Kind0Row1267 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1267_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1268_sub : n41SharedS10A5L5R127J101T2Kind0Row1268 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1268_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1271_sub : n41SharedS10A5L5R127J101T2Kind0Row1271 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1271_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1272_sub : n41SharedS10A5L5R127J101T2Kind0Row1272 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1272_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1274_sub : n41SharedS10A5L5R127J101T2Kind0Row1274 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1274_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1275_sub : n41SharedS10A5L5R127J101T2Kind0Row1275 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1275_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1276_sub : n41SharedS10A5L5R127J101T2Kind0Row1276 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1276_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1278_sub : n41SharedS10A5L5R127J101T2Kind0Row1278 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1278_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1279_sub : n41SharedS10A5L5R127J101T2Kind0Row1279 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1279_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1281_sub : n41SharedS10A5L5R127J101T2Kind0Row1281 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1281_sub
end ProofLab.Erdos1011N41
