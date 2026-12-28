import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row2069 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2070 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2071 : Erdos1011Row := ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2072 : Erdos1011Row := ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2073 : Erdos1011Row := ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2074 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2075 : Erdos1011Row := ⟨[(59, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2080 : Erdos1011Row := ⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2081 : Erdos1011Row := ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2082 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2088 : Erdos1011Row := ⟨[(7, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row2089 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk91 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row2069,n41SharedS10A5L5R127J101T2Kind0Row2070,n41SharedS10A5L5R127J101T2Kind0Row2071,n41SharedS10A5L5R127J101T2Kind0Row2072,n41SharedS10A5L5R127J101T2Kind0Row2073,n41SharedS10A5L5R127J101T2Kind0Row2074,n41SharedS10A5L5R127J101T2Kind0Row2075,n41SharedS10A5L5R127J101T2Kind0Row2080,n41SharedS10A5L5R127J101T2Kind0Row2081,n41SharedS10A5L5R127J101T2Kind0Row2082,n41SharedS10A5L5R127J101T2Kind0Row2088,n41SharedS10A5L5R127J101T2Kind0Row2089]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk91_eq : n41SharedS10A5L5R127J101T2Kind0Chunk91 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [2069, 2070, 2071, 2072, 2073, 2074, 2075, 2080, 2081, 2082, 2088, 2089] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk91_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk91, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk91_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row2069_sub : n41SharedS10A5L5R127J101T2Kind0Row2069 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2069_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2070_sub : n41SharedS10A5L5R127J101T2Kind0Row2070 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2070_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2071_sub : n41SharedS10A5L5R127J101T2Kind0Row2071 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2071_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2072_sub : n41SharedS10A5L5R127J101T2Kind0Row2072 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2072_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2073_sub : n41SharedS10A5L5R127J101T2Kind0Row2073 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2073_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2074_sub : n41SharedS10A5L5R127J101T2Kind0Row2074 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2074_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2075_sub : n41SharedS10A5L5R127J101T2Kind0Row2075 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2075_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2080_sub : n41SharedS10A5L5R127J101T2Kind0Row2080 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2080_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2081_sub : n41SharedS10A5L5R127J101T2Kind0Row2081 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2081_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2082_sub : n41SharedS10A5L5R127J101T2Kind0Row2082 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2082_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2088_sub : n41SharedS10A5L5R127J101T2Kind0Row2088 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2088_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row2089_sub : n41SharedS10A5L5R127J101T2Kind0Row2089 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk91_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row2089_sub
end ProofLab.Erdos1011N41
