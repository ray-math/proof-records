import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row93 : Erdos1011Row := ⟨[(35, (1 : Int)), (39, (1 : Int)), (59, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row96 : Erdos1011Row := ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row101 : Erdos1011Row := ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row102 : Erdos1011Row := ⟨[(45, (1 : Int)), (48, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row150 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row180 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row190 : Erdos1011Row := ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row191 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row211 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row213 : Erdos1011Row := ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row221 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row222 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk3 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row93,n41SharedS10A5L5R127J101T5Kind0Row96,n41SharedS10A5L5R127J101T5Kind0Row101,n41SharedS10A5L5R127J101T5Kind0Row102,n41SharedS10A5L5R127J101T5Kind0Row150,n41SharedS10A5L5R127J101T5Kind0Row180,n41SharedS10A5L5R127J101T5Kind0Row190,n41SharedS10A5L5R127J101T5Kind0Row191,n41SharedS10A5L5R127J101T5Kind0Row211,n41SharedS10A5L5R127J101T5Kind0Row213,n41SharedS10A5L5R127J101T5Kind0Row221,n41SharedS10A5L5R127J101T5Kind0Row222]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk3_eq : n41SharedS10A5L5R127J101T5Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [93, 96, 101, 102, 150, 180, 190, 191, 211, 213, 221, 222] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk3_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk3, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row93_sub : n41SharedS10A5L5R127J101T5Kind0Row93 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row93_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row96_sub : n41SharedS10A5L5R127J101T5Kind0Row96 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row96_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row101_sub : n41SharedS10A5L5R127J101T5Kind0Row101 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row101_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row102_sub : n41SharedS10A5L5R127J101T5Kind0Row102 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row102_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row150_sub : n41SharedS10A5L5R127J101T5Kind0Row150 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row150_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row180_sub : n41SharedS10A5L5R127J101T5Kind0Row180 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row180_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row190_sub : n41SharedS10A5L5R127J101T5Kind0Row190 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row190_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row191_sub : n41SharedS10A5L5R127J101T5Kind0Row191 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row191_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row211_sub : n41SharedS10A5L5R127J101T5Kind0Row211 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row211_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row213_sub : n41SharedS10A5L5R127J101T5Kind0Row213 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row213_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row221_sub : n41SharedS10A5L5R127J101T5Kind0Row221 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row221_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row222_sub : n41SharedS10A5L5R127J101T5Kind0Row222 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row222_sub
end ProofLab.Erdos1011N41
