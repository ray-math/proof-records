import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row2093 : Erdos1011Row := ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2098 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2102 : Erdos1011Row := ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2103 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2104 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2110 : Erdos1011Row := ⟨[(27, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2112 : Erdos1011Row := ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2113 : Erdos1011Row := ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2115 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2120 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2124 : Erdos1011Row := ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row2126 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk81 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row2093,n41SharedS10A5L5R253J101T3Kind0Row2098,n41SharedS10A5L5R253J101T3Kind0Row2102,n41SharedS10A5L5R253J101T3Kind0Row2103,n41SharedS10A5L5R253J101T3Kind0Row2104,n41SharedS10A5L5R253J101T3Kind0Row2110,n41SharedS10A5L5R253J101T3Kind0Row2112,n41SharedS10A5L5R253J101T3Kind0Row2113,n41SharedS10A5L5R253J101T3Kind0Row2115,n41SharedS10A5L5R253J101T3Kind0Row2120,n41SharedS10A5L5R253J101T3Kind0Row2124,n41SharedS10A5L5R253J101T3Kind0Row2126]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk81_eq : n41SharedS10A5L5R253J101T3Kind0Chunk81 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [2093, 2098, 2102, 2103, 2104, 2110, 2112, 2113, 2115, 2120, 2124, 2126] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk81_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk81, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk81_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row2093_sub : n41SharedS10A5L5R253J101T3Kind0Row2093 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2093_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2098_sub : n41SharedS10A5L5R253J101T3Kind0Row2098 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2098_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2102_sub : n41SharedS10A5L5R253J101T3Kind0Row2102 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2102_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2103_sub : n41SharedS10A5L5R253J101T3Kind0Row2103 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2103_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2104_sub : n41SharedS10A5L5R253J101T3Kind0Row2104 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2104_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2110_sub : n41SharedS10A5L5R253J101T3Kind0Row2110 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2110_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2112_sub : n41SharedS10A5L5R253J101T3Kind0Row2112 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2112_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2113_sub : n41SharedS10A5L5R253J101T3Kind0Row2113 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2113_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2115_sub : n41SharedS10A5L5R253J101T3Kind0Row2115 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2115_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2120_sub : n41SharedS10A5L5R253J101T3Kind0Row2120 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2120_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2124_sub : n41SharedS10A5L5R253J101T3Kind0Row2124 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2124_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row2126_sub : n41SharedS10A5L5R253J101T3Kind0Row2126 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row2126_sub
end ProofLab.Erdos1011N41
