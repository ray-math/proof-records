import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row103 : Erdos1011Row := ⟨[(45, (1 : Int)), (49, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row104 : Erdos1011Row := ⟨[(46, (1 : Int)), (47, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row106 : Erdos1011Row := ⟨[(46, (1 : Int)), (49, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row110 : Erdos1011Row := ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row113 : Erdos1011Row := ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row114 : Erdos1011Row := ⟨[(57, (1 : Int)), (59, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row116 : Erdos1011Row := ⟨[(67, (1 : Int)), (68, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row117 : Erdos1011Row := ⟨[(67, (1 : Int)), (69, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row130 : Erdos1011Row := ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row134 : Erdos1011Row := ⟨[(24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row150 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk4 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row101,n41SharedS10A5L5R253J101T3Kind0Row103,n41SharedS10A5L5R253J101T3Kind0Row104,n41SharedS10A5L5R253J101T3Kind0Row106,n41SharedS10A5L5R253J101T3Kind0Row110,n41SharedS10A5L5R253J101T3Kind0Row113,n41SharedS10A5L5R253J101T3Kind0Row114,n41SharedS10A5L5R253J101T3Kind0Row116,n41SharedS10A5L5R253J101T3Kind0Row117,n41SharedS10A5L5R253J101T3Kind0Row130,n41SharedS10A5L5R253J101T3Kind0Row134,n41SharedS10A5L5R253J101T3Kind0Row150]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk4_eq : n41SharedS10A5L5R253J101T3Kind0Chunk4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [101, 103, 104, 106, 110, 113, 114, 116, 117, 130, 134, 150] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk4_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row101_sub : n41SharedS10A5L5R253J101T3Kind0Row101 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row101_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row103_sub : n41SharedS10A5L5R253J101T3Kind0Row103 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row103_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row104_sub : n41SharedS10A5L5R253J101T3Kind0Row104 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row104_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row106_sub : n41SharedS10A5L5R253J101T3Kind0Row106 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row106_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row110_sub : n41SharedS10A5L5R253J101T3Kind0Row110 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row110_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row113_sub : n41SharedS10A5L5R253J101T3Kind0Row113 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row113_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row114_sub : n41SharedS10A5L5R253J101T3Kind0Row114 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row114_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row116_sub : n41SharedS10A5L5R253J101T3Kind0Row116 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row116_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row117_sub : n41SharedS10A5L5R253J101T3Kind0Row117 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row117_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row130_sub : n41SharedS10A5L5R253J101T3Kind0Row130 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row130_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row134_sub : n41SharedS10A5L5R253J101T3Kind0Row134 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row134_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row150_sub : n41SharedS10A5L5R253J101T3Kind0Row150 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row150_sub
end ProofLab.Erdos1011N41
