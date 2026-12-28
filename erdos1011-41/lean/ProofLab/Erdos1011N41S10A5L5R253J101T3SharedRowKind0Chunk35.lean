import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1052 : Erdos1011Row := ⟨[(38, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1054 : Erdos1011Row := ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1055 : Erdos1011Row := ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1056 : Erdos1011Row := ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1057 : Erdos1011Row := ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1058 : Erdos1011Row := ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1062 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1065 : Erdos1011Row := ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1066 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1067 : Erdos1011Row := ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1068 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1069 : Erdos1011Row := ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk35 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1052,n41SharedS10A5L5R253J101T3Kind0Row1054,n41SharedS10A5L5R253J101T3Kind0Row1055,n41SharedS10A5L5R253J101T3Kind0Row1056,n41SharedS10A5L5R253J101T3Kind0Row1057,n41SharedS10A5L5R253J101T3Kind0Row1058,n41SharedS10A5L5R253J101T3Kind0Row1062,n41SharedS10A5L5R253J101T3Kind0Row1065,n41SharedS10A5L5R253J101T3Kind0Row1066,n41SharedS10A5L5R253J101T3Kind0Row1067,n41SharedS10A5L5R253J101T3Kind0Row1068,n41SharedS10A5L5R253J101T3Kind0Row1069]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk35_eq : n41SharedS10A5L5R253J101T3Kind0Chunk35 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1052, 1054, 1055, 1056, 1057, 1058, 1062, 1065, 1066, 1067, 1068, 1069] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk35_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk35, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk35_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1052_sub : n41SharedS10A5L5R253J101T3Kind0Row1052 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1052_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1054_sub : n41SharedS10A5L5R253J101T3Kind0Row1054 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1054_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1055_sub : n41SharedS10A5L5R253J101T3Kind0Row1055 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1055_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1056_sub : n41SharedS10A5L5R253J101T3Kind0Row1056 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1056_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1057_sub : n41SharedS10A5L5R253J101T3Kind0Row1057 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1057_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1058_sub : n41SharedS10A5L5R253J101T3Kind0Row1058 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1058_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1062_sub : n41SharedS10A5L5R253J101T3Kind0Row1062 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1062_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1065_sub : n41SharedS10A5L5R253J101T3Kind0Row1065 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1065_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1066_sub : n41SharedS10A5L5R253J101T3Kind0Row1066 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1066_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1067_sub : n41SharedS10A5L5R253J101T3Kind0Row1067 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1067_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1068_sub : n41SharedS10A5L5R253J101T3Kind0Row1068 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1068_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1069_sub : n41SharedS10A5L5R253J101T3Kind0Row1069 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk35_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1069_sub
end ProofLab.Erdos1011N41
