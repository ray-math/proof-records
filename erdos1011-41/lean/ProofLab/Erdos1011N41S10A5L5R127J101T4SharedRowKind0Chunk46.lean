import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1080 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1081 : Erdos1011Row := ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1082 : Erdos1011Row := ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1083 : Erdos1011Row := ⟨[(621, (1 : Int)), (3, (-1 : Int)), (9, (-1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1084 : Erdos1011Row := ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1085 : Erdos1011Row := ⟨[(9, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1086 : Erdos1011Row := ⟨[(39, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1091 : Erdos1011Row := ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1092 : Erdos1011Row := ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1093 : Erdos1011Row := ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1094 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1095 : Erdos1011Row := ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk46 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1080,n41SharedS10A5L5R127J101T4Kind0Row1081,n41SharedS10A5L5R127J101T4Kind0Row1082,n41SharedS10A5L5R127J101T4Kind0Row1083,n41SharedS10A5L5R127J101T4Kind0Row1084,n41SharedS10A5L5R127J101T4Kind0Row1085,n41SharedS10A5L5R127J101T4Kind0Row1086,n41SharedS10A5L5R127J101T4Kind0Row1091,n41SharedS10A5L5R127J101T4Kind0Row1092,n41SharedS10A5L5R127J101T4Kind0Row1093,n41SharedS10A5L5R127J101T4Kind0Row1094,n41SharedS10A5L5R127J101T4Kind0Row1095]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk46_eq : n41SharedS10A5L5R127J101T4Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1080, 1081, 1082, 1083, 1084, 1085, 1086, 1091, 1092, 1093, 1094, 1095] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk46_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk46, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk46_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1080_sub : n41SharedS10A5L5R127J101T4Kind0Row1080 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1080_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1081_sub : n41SharedS10A5L5R127J101T4Kind0Row1081 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1081_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1082_sub : n41SharedS10A5L5R127J101T4Kind0Row1082 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1082_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1083_sub : n41SharedS10A5L5R127J101T4Kind0Row1083 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1083_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1084_sub : n41SharedS10A5L5R127J101T4Kind0Row1084 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1084_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1085_sub : n41SharedS10A5L5R127J101T4Kind0Row1085 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1085_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1086_sub : n41SharedS10A5L5R127J101T4Kind0Row1086 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1086_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1091_sub : n41SharedS10A5L5R127J101T4Kind0Row1091 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1091_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1092_sub : n41SharedS10A5L5R127J101T4Kind0Row1092 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1092_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1093_sub : n41SharedS10A5L5R127J101T4Kind0Row1093 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1093_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1094_sub : n41SharedS10A5L5R127J101T4Kind0Row1094 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1094_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1095_sub : n41SharedS10A5L5R127J101T4Kind0Row1095 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1095_sub
end ProofLab.Erdos1011N41
