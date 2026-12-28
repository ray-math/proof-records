import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row104 : Erdos1011Row := ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row105 : Erdos1011Row := ⟨[(46, (1 : Int)), (48, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row114 : Erdos1011Row := ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row115 : Erdos1011Row := ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row116 : Erdos1011Row := ⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row117 : Erdos1011Row := ⟨[(67, (1 : Int)), (69, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row118 : Erdos1011Row := ⟨[(68, (1 : Int)), (69, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk4 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row101,n41SharedS10A5L5R127J101T2Kind0Row102,n41SharedS10A5L5R127J101T2Kind0Row103,n41SharedS10A5L5R127J101T2Kind0Row104,n41SharedS10A5L5R127J101T2Kind0Row105,n41SharedS10A5L5R127J101T2Kind0Row106,n41SharedS10A5L5R127J101T2Kind0Row113,n41SharedS10A5L5R127J101T2Kind0Row114,n41SharedS10A5L5R127J101T2Kind0Row115,n41SharedS10A5L5R127J101T2Kind0Row116,n41SharedS10A5L5R127J101T2Kind0Row117,n41SharedS10A5L5R127J101T2Kind0Row118]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk4_eq : n41SharedS10A5L5R127J101T2Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [101, 102, 103, 104, 105, 106, 113, 114, 115, 116, 117, 118] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk4_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk4, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row101_sub : n41SharedS10A5L5R127J101T2Kind0Row101 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row101_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row102_sub : n41SharedS10A5L5R127J101T2Kind0Row102 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row102_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row103_sub : n41SharedS10A5L5R127J101T2Kind0Row103 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row103_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row104_sub : n41SharedS10A5L5R127J101T2Kind0Row104 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row104_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row105_sub : n41SharedS10A5L5R127J101T2Kind0Row105 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row105_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row106_sub : n41SharedS10A5L5R127J101T2Kind0Row106 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row106_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row113_sub : n41SharedS10A5L5R127J101T2Kind0Row113 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row113_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row114_sub : n41SharedS10A5L5R127J101T2Kind0Row114 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row114_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row115_sub : n41SharedS10A5L5R127J101T2Kind0Row115 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row115_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row116_sub : n41SharedS10A5L5R127J101T2Kind0Row116 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row116_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row117_sub : n41SharedS10A5L5R127J101T2Kind0Row117 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row117_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row118_sub : n41SharedS10A5L5R127J101T2Kind0Row118 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row118_sub
end ProofLab.Erdos1011N41
