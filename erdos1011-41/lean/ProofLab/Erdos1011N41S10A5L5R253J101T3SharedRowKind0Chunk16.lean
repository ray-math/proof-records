import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row487 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row490 : Erdos1011Row := ⟨[(36, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row491 : Erdos1011Row := ⟨[(37, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row493 : Erdos1011Row := ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row494 : Erdos1011Row := ⟨[(67, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row498 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row500 : Erdos1011Row := ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row501 : Erdos1011Row := ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row503 : Erdos1011Row := ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row504 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row505 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row509 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk16 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row487,n41SharedS10A5L5R253J101T3Kind0Row490,n41SharedS10A5L5R253J101T3Kind0Row491,n41SharedS10A5L5R253J101T3Kind0Row493,n41SharedS10A5L5R253J101T3Kind0Row494,n41SharedS10A5L5R253J101T3Kind0Row498,n41SharedS10A5L5R253J101T3Kind0Row500,n41SharedS10A5L5R253J101T3Kind0Row501,n41SharedS10A5L5R253J101T3Kind0Row503,n41SharedS10A5L5R253J101T3Kind0Row504,n41SharedS10A5L5R253J101T3Kind0Row505,n41SharedS10A5L5R253J101T3Kind0Row509]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk16_eq : n41SharedS10A5L5R253J101T3Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [487, 490, 491, 493, 494, 498, 500, 501, 503, 504, 505, 509] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk16_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk16, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row487_sub : n41SharedS10A5L5R253J101T3Kind0Row487 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row487_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row490_sub : n41SharedS10A5L5R253J101T3Kind0Row490 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row490_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row491_sub : n41SharedS10A5L5R253J101T3Kind0Row491 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row491_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row493_sub : n41SharedS10A5L5R253J101T3Kind0Row493 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row493_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row494_sub : n41SharedS10A5L5R253J101T3Kind0Row494 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row494_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row498_sub : n41SharedS10A5L5R253J101T3Kind0Row498 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row498_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row500_sub : n41SharedS10A5L5R253J101T3Kind0Row500 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row500_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row501_sub : n41SharedS10A5L5R253J101T3Kind0Row501 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row501_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row503_sub : n41SharedS10A5L5R253J101T3Kind0Row503 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row503_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row504_sub : n41SharedS10A5L5R253J101T3Kind0Row504 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row504_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row505_sub : n41SharedS10A5L5R253J101T3Kind0Row505 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row505_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row509_sub : n41SharedS10A5L5R253J101T3Kind0Row509 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row509_sub
end ProofLab.Erdos1011N41
