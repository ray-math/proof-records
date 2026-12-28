import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row104 : Erdos1011Row := ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row108 : Erdos1011Row := ⟨[(47, (1 : Int)), (49, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row109 : Erdos1011Row := ⟨[(48, (1 : Int)), (49, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row110 : Erdos1011Row := ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row112 : Erdos1011Row := ⟨[(56, (1 : Int)), (59, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row114 : Erdos1011Row := ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk5 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row101,n41SharedS10A5L5R127J101T3Kind0Row102,n41SharedS10A5L5R127J101T3Kind0Row103,n41SharedS10A5L5R127J101T3Kind0Row104,n41SharedS10A5L5R127J101T3Kind0Row105,n41SharedS10A5L5R127J101T3Kind0Row106,n41SharedS10A5L5R127J101T3Kind0Row108,n41SharedS10A5L5R127J101T3Kind0Row109,n41SharedS10A5L5R127J101T3Kind0Row110,n41SharedS10A5L5R127J101T3Kind0Row112,n41SharedS10A5L5R127J101T3Kind0Row113,n41SharedS10A5L5R127J101T3Kind0Row114]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk5_eq : n41SharedS10A5L5R127J101T3Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [101, 102, 103, 104, 105, 106, 108, 109, 110, 112, 113, 114] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk5_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk5, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row101_sub : n41SharedS10A5L5R127J101T3Kind0Row101 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row101_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row102_sub : n41SharedS10A5L5R127J101T3Kind0Row102 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row102_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row103_sub : n41SharedS10A5L5R127J101T3Kind0Row103 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row103_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row104_sub : n41SharedS10A5L5R127J101T3Kind0Row104 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row104_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row105_sub : n41SharedS10A5L5R127J101T3Kind0Row105 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row105_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row106_sub : n41SharedS10A5L5R127J101T3Kind0Row106 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row106_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row108_sub : n41SharedS10A5L5R127J101T3Kind0Row108 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row108_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row109_sub : n41SharedS10A5L5R127J101T3Kind0Row109 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row109_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row110_sub : n41SharedS10A5L5R127J101T3Kind0Row110 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row110_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row112_sub : n41SharedS10A5L5R127J101T3Kind0Row112 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row112_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row113_sub : n41SharedS10A5L5R127J101T3Kind0Row113 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row113_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row114_sub : n41SharedS10A5L5R127J101T3Kind0Row114 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row114_sub
end ProofLab.Erdos1011N41
