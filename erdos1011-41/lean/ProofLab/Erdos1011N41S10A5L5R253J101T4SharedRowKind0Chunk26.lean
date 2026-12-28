import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row1055 : Erdos1011Row := ⟨[(58, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1056 : Erdos1011Row := ⟨[(67, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1057 : Erdos1011Row := ⟨[(68, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1058 : Erdos1011Row := ⟨[(78, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1062 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1065 : Erdos1011Row := ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1067 : Erdos1011Row := ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1071 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1072 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1075 : Erdos1011Row := ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1076 : Erdos1011Row := ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row1079 : Erdos1011Row := ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row1055,n41SharedS10A5L5R253J101T4Kind0Row1056,n41SharedS10A5L5R253J101T4Kind0Row1057,n41SharedS10A5L5R253J101T4Kind0Row1058,n41SharedS10A5L5R253J101T4Kind0Row1062,n41SharedS10A5L5R253J101T4Kind0Row1065,n41SharedS10A5L5R253J101T4Kind0Row1067,n41SharedS10A5L5R253J101T4Kind0Row1071,n41SharedS10A5L5R253J101T4Kind0Row1072,n41SharedS10A5L5R253J101T4Kind0Row1075,n41SharedS10A5L5R253J101T4Kind0Row1076,n41SharedS10A5L5R253J101T4Kind0Row1079]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk26_eq : n41SharedS10A5L5R253J101T4Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [1055, 1056, 1057, 1058, 1062, 1065, 1067, 1071, 1072, 1075, 1076, 1079] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk26, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row1055_sub : n41SharedS10A5L5R253J101T4Kind0Row1055 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1055_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1056_sub : n41SharedS10A5L5R253J101T4Kind0Row1056 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1056_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1057_sub : n41SharedS10A5L5R253J101T4Kind0Row1057 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1057_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1058_sub : n41SharedS10A5L5R253J101T4Kind0Row1058 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1058_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1062_sub : n41SharedS10A5L5R253J101T4Kind0Row1062 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1062_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1065_sub : n41SharedS10A5L5R253J101T4Kind0Row1065 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1065_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1067_sub : n41SharedS10A5L5R253J101T4Kind0Row1067 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1067_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1071_sub : n41SharedS10A5L5R253J101T4Kind0Row1071 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1071_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1072_sub : n41SharedS10A5L5R253J101T4Kind0Row1072 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1072_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1075_sub : n41SharedS10A5L5R253J101T4Kind0Row1075 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1075_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1076_sub : n41SharedS10A5L5R253J101T4Kind0Row1076 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1076_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row1079_sub : n41SharedS10A5L5R253J101T4Kind0Row1079 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row1079_sub
end ProofLab.Erdos1011N41
