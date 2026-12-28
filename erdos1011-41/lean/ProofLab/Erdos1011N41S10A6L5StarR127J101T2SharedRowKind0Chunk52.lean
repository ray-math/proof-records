import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1259 : Erdos1011Row := ⟨[(69, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1262 : Erdos1011Row := ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1263 : Erdos1011Row := ⟨[(19, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1264 : Erdos1011Row := ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1265 : Erdos1011Row := ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1266 : Erdos1011Row := ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1267 : Erdos1011Row := ⟨[(692, (1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1268 : Erdos1011Row := ⟨[(46, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1269 : Erdos1011Row := ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1270 : Erdos1011Row := ⟨[(69, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1271 : Erdos1011Row := ⟨[(694, (1 : Int)), (14, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (46, (-1 : Int)), (49, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1272 : Erdos1011Row := ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1259,n41SharedS10A6L5StarR127J101T2Kind0Row1262,n41SharedS10A6L5StarR127J101T2Kind0Row1263,n41SharedS10A6L5StarR127J101T2Kind0Row1264,n41SharedS10A6L5StarR127J101T2Kind0Row1265,n41SharedS10A6L5StarR127J101T2Kind0Row1266,n41SharedS10A6L5StarR127J101T2Kind0Row1267,n41SharedS10A6L5StarR127J101T2Kind0Row1268,n41SharedS10A6L5StarR127J101T2Kind0Row1269,n41SharedS10A6L5StarR127J101T2Kind0Row1270,n41SharedS10A6L5StarR127J101T2Kind0Row1271,n41SharedS10A6L5StarR127J101T2Kind0Row1272]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk52_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1259, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 1269, 1270, 1271, 1272] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk52, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1259_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1259_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1262_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1262_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1263_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1263_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1264_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1264_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1265_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1265 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1265_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1266_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1266_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1267_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1267 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1267_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1268_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1268 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1268_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1269_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1269 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1269_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1270_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1270 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1270_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1271_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1271 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1271_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1272_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1272 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1272_sub
end ProofLab.Erdos1011N41
