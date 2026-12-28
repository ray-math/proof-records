import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row118 : Erdos1011Row := ⟨[(68, (1 : Int)), (69, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row124 : Erdos1011Row := ⟨[(24, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row142 : Erdos1011Row := ⟨[(13, (-1 : Int)), (16, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row150 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row180 : Erdos1011Row := ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row182 : Erdos1011Row := ⟨[(35, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row185 : Erdos1011Row := ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row190 : Erdos1011Row := ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row191 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row192 : Erdos1011Row := ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row196 : Erdos1011Row := ⟨[(45, (1 : Int)), (152, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row211 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk5 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row118,n41SharedS10A5L5R127J101T4Kind0Row124,n41SharedS10A5L5R127J101T4Kind0Row142,n41SharedS10A5L5R127J101T4Kind0Row150,n41SharedS10A5L5R127J101T4Kind0Row180,n41SharedS10A5L5R127J101T4Kind0Row182,n41SharedS10A5L5R127J101T4Kind0Row185,n41SharedS10A5L5R127J101T4Kind0Row190,n41SharedS10A5L5R127J101T4Kind0Row191,n41SharedS10A5L5R127J101T4Kind0Row192,n41SharedS10A5L5R127J101T4Kind0Row196,n41SharedS10A5L5R127J101T4Kind0Row211]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk5_eq : n41SharedS10A5L5R127J101T4Kind0Chunk5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [118, 124, 142, 150, 180, 182, 185, 190, 191, 192, 196, 211] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk5_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk5, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row118_sub : n41SharedS10A5L5R127J101T4Kind0Row118 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row118_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row124_sub : n41SharedS10A5L5R127J101T4Kind0Row124 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row124_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row142_sub : n41SharedS10A5L5R127J101T4Kind0Row142 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row142_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row150_sub : n41SharedS10A5L5R127J101T4Kind0Row150 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row150_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row180_sub : n41SharedS10A5L5R127J101T4Kind0Row180 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row180_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row182_sub : n41SharedS10A5L5R127J101T4Kind0Row182 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row182_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row185_sub : n41SharedS10A5L5R127J101T4Kind0Row185 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row185_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row190_sub : n41SharedS10A5L5R127J101T4Kind0Row190 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row190_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row191_sub : n41SharedS10A5L5R127J101T4Kind0Row191 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row191_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row192_sub : n41SharedS10A5L5R127J101T4Kind0Row192 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row192_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row196_sub : n41SharedS10A5L5R127J101T4Kind0Row196 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row196_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row211_sub : n41SharedS10A5L5R127J101T4Kind0Row211 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row211_sub
end ProofLab.Erdos1011N41
