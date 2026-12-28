import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row417 : Erdos1011Row := ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row418 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row421 : Erdos1011Row := ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row422 : Erdos1011Row := ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row426 : Erdos1011Row := ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row427 : Erdos1011Row := ⟨[(46, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row428 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row429 : Erdos1011Row := ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row432 : Erdos1011Row := ⟨[(57, (1 : Int)), (324, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row433 : Erdos1011Row := ⟨[(67, (1 : Int)), (324, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row437 : Erdos1011Row := ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row439 : Erdos1011Row := ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk16 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row417,n41SharedS10A5L5R127J101T3Kind0Row418,n41SharedS10A5L5R127J101T3Kind0Row421,n41SharedS10A5L5R127J101T3Kind0Row422,n41SharedS10A5L5R127J101T3Kind0Row426,n41SharedS10A5L5R127J101T3Kind0Row427,n41SharedS10A5L5R127J101T3Kind0Row428,n41SharedS10A5L5R127J101T3Kind0Row429,n41SharedS10A5L5R127J101T3Kind0Row432,n41SharedS10A5L5R127J101T3Kind0Row433,n41SharedS10A5L5R127J101T3Kind0Row437,n41SharedS10A5L5R127J101T3Kind0Row439]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk16_eq : n41SharedS10A5L5R127J101T3Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [417, 418, 421, 422, 426, 427, 428, 429, 432, 433, 437, 439] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk16_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk16, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row417_sub : n41SharedS10A5L5R127J101T3Kind0Row417 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row417_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row418_sub : n41SharedS10A5L5R127J101T3Kind0Row418 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row418_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row421_sub : n41SharedS10A5L5R127J101T3Kind0Row421 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row421_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row422_sub : n41SharedS10A5L5R127J101T3Kind0Row422 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row422_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row426_sub : n41SharedS10A5L5R127J101T3Kind0Row426 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row426_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row427_sub : n41SharedS10A5L5R127J101T3Kind0Row427 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row427_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row428_sub : n41SharedS10A5L5R127J101T3Kind0Row428 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row428_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row429_sub : n41SharedS10A5L5R127J101T3Kind0Row429 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row429_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row432_sub : n41SharedS10A5L5R127J101T3Kind0Row432 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row432_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row433_sub : n41SharedS10A5L5R127J101T3Kind0Row433 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row433_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row437_sub : n41SharedS10A5L5R127J101T3Kind0Row437 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row437_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row439_sub : n41SharedS10A5L5R127J101T3Kind0Row439 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row439_sub
end ProofLab.Erdos1011N41
