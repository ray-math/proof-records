import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1060 : Erdos1011Row := ⟨[(45, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1061 : Erdos1011Row := ⟨[(46, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1062 : Erdos1011Row := ⟨[(47, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1063 : Erdos1011Row := ⟨[(48, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1065 : Erdos1011Row := ⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1066 : Erdos1011Row := ⟨[(58, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1067 : Erdos1011Row := ⟨[(67, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1068 : Erdos1011Row := ⟨[(68, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1069 : Erdos1011Row := ⟨[(78, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1071 : Erdos1011Row := ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1072 : Erdos1011Row := ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1073 : Erdos1011Row := ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk36 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1060,n41SharedS10A5L5R127J101T2Kind0Row1061,n41SharedS10A5L5R127J101T2Kind0Row1062,n41SharedS10A5L5R127J101T2Kind0Row1063,n41SharedS10A5L5R127J101T2Kind0Row1065,n41SharedS10A5L5R127J101T2Kind0Row1066,n41SharedS10A5L5R127J101T2Kind0Row1067,n41SharedS10A5L5R127J101T2Kind0Row1068,n41SharedS10A5L5R127J101T2Kind0Row1069,n41SharedS10A5L5R127J101T2Kind0Row1071,n41SharedS10A5L5R127J101T2Kind0Row1072,n41SharedS10A5L5R127J101T2Kind0Row1073]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk36_eq : n41SharedS10A5L5R127J101T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1060, 1061, 1062, 1063, 1065, 1066, 1067, 1068, 1069, 1071, 1072, 1073] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk36_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk36, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk36_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1060_sub : n41SharedS10A5L5R127J101T2Kind0Row1060 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1060_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1061_sub : n41SharedS10A5L5R127J101T2Kind0Row1061 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1061_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1062_sub : n41SharedS10A5L5R127J101T2Kind0Row1062 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1062_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1063_sub : n41SharedS10A5L5R127J101T2Kind0Row1063 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1063_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1065_sub : n41SharedS10A5L5R127J101T2Kind0Row1065 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1065_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1066_sub : n41SharedS10A5L5R127J101T2Kind0Row1066 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1066_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1067_sub : n41SharedS10A5L5R127J101T2Kind0Row1067 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1067_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1068_sub : n41SharedS10A5L5R127J101T2Kind0Row1068 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1068_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1069_sub : n41SharedS10A5L5R127J101T2Kind0Row1069 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1069_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1071_sub : n41SharedS10A5L5R127J101T2Kind0Row1071 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1071_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1072_sub : n41SharedS10A5L5R127J101T2Kind0Row1072 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1072_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1073_sub : n41SharedS10A5L5R127J101T2Kind0Row1073 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1073_sub
end ProofLab.Erdos1011N41
