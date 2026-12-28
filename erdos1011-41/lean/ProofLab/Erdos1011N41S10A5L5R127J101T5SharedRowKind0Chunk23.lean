import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row1066 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1067 : Erdos1011Row := ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1068 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1069 : Erdos1011Row := ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1071 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1072 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1073 : Erdos1011Row := ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1074 : Erdos1011Row := ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1075 : Erdos1011Row := ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1076 : Erdos1011Row := ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1080 : Erdos1011Row := ⟨[(29, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row1081 : Erdos1011Row := ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row1066,n41SharedS10A5L5R127J101T5Kind0Row1067,n41SharedS10A5L5R127J101T5Kind0Row1068,n41SharedS10A5L5R127J101T5Kind0Row1069,n41SharedS10A5L5R127J101T5Kind0Row1071,n41SharedS10A5L5R127J101T5Kind0Row1072,n41SharedS10A5L5R127J101T5Kind0Row1073,n41SharedS10A5L5R127J101T5Kind0Row1074,n41SharedS10A5L5R127J101T5Kind0Row1075,n41SharedS10A5L5R127J101T5Kind0Row1076,n41SharedS10A5L5R127J101T5Kind0Row1080,n41SharedS10A5L5R127J101T5Kind0Row1081]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk23_eq : n41SharedS10A5L5R127J101T5Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [1066, 1067, 1068, 1069, 1071, 1072, 1073, 1074, 1075, 1076, 1080, 1081] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk23, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row1066_sub : n41SharedS10A5L5R127J101T5Kind0Row1066 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1066_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1067_sub : n41SharedS10A5L5R127J101T5Kind0Row1067 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1067_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1068_sub : n41SharedS10A5L5R127J101T5Kind0Row1068 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1068_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1069_sub : n41SharedS10A5L5R127J101T5Kind0Row1069 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1069_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1071_sub : n41SharedS10A5L5R127J101T5Kind0Row1071 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1071_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1072_sub : n41SharedS10A5L5R127J101T5Kind0Row1072 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1072_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1073_sub : n41SharedS10A5L5R127J101T5Kind0Row1073 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1073_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1074_sub : n41SharedS10A5L5R127J101T5Kind0Row1074 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1074_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1075_sub : n41SharedS10A5L5R127J101T5Kind0Row1075 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1075_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1076_sub : n41SharedS10A5L5R127J101T5Kind0Row1076 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1076_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1080_sub : n41SharedS10A5L5R127J101T5Kind0Row1080 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1080_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row1081_sub : n41SharedS10A5L5R127J101T5Kind0Row1081 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row1081_sub
end ProofLab.Erdos1011N41
