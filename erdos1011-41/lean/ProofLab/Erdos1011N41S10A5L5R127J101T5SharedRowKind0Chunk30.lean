import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1249 : Erdos1011Row := ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1250 : Erdos1011Row := ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1252 : Erdos1011Row := ⟨[(35, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1253 : Erdos1011Row := ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1256 : Erdos1011Row := ⟨[(59, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1257 : Erdos1011Row := ⟨[(69, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1259 : Erdos1011Row := ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1262 : Erdos1011Row := ⟨[(9, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1267 : Erdos1011Row := ⟨[(59, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1268 : Erdos1011Row := ⟨[(69, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1271 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk30 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1249,n41SharedS10A5L5R127J101T5Kind0Row1250,n41SharedS10A5L5R127J101T5Kind0Row1252,n41SharedS10A5L5R127J101T5Kind0Row1253,n41SharedS10A5L5R127J101T5Kind0Row1256,n41SharedS10A5L5R127J101T5Kind0Row1257,n41SharedS10A5L5R127J101T5Kind0Row1259,n41SharedS10A5L5R127J101T5Kind0Row1262,n41SharedS10A5L5R127J101T5Kind0Row1264,n41SharedS10A5L5R127J101T5Kind0Row1267,n41SharedS10A5L5R127J101T5Kind0Row1268,n41SharedS10A5L5R127J101T5Kind0Row1271]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk30_eq : n41SharedS10A5L5R127J101T5Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1249, 1250, 1252, 1253, 1256, 1257, 1259, 1262, 1264, 1267, 1268, 1271] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk30_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk30, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk30_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1249_sub : n41SharedS10A5L5R127J101T5Kind0Row1249 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1249_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1250_sub : n41SharedS10A5L5R127J101T5Kind0Row1250 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1250_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1252_sub : n41SharedS10A5L5R127J101T5Kind0Row1252 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1252_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1253_sub : n41SharedS10A5L5R127J101T5Kind0Row1253 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1253_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1256_sub : n41SharedS10A5L5R127J101T5Kind0Row1256 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1256_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1257_sub : n41SharedS10A5L5R127J101T5Kind0Row1257 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1257_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1259_sub : n41SharedS10A5L5R127J101T5Kind0Row1259 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1259_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1262_sub : n41SharedS10A5L5R127J101T5Kind0Row1262 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1262_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1264_sub : n41SharedS10A5L5R127J101T5Kind0Row1264 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1264_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1267_sub : n41SharedS10A5L5R127J101T5Kind0Row1267 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1267_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1268_sub : n41SharedS10A5L5R127J101T5Kind0Row1268 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1268_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1271_sub : n41SharedS10A5L5R127J101T5Kind0Row1271 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1271_sub
end ProofLab.Erdos1011N41
