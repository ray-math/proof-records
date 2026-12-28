import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row411 : Erdos1011Row := ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row414 : Erdos1011Row := ⟨[(47, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row415 : Erdos1011Row := ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row418 : Erdos1011Row := ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row421 : Erdos1011Row := ⟨[(47, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row422 : Erdos1011Row := ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row426 : Erdos1011Row := ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row428 : Erdos1011Row := ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row429 : Erdos1011Row := ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row432 : Erdos1011Row := ⟨[(57, (1 : Int)), (324, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row437 : Erdos1011Row := ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row439 : Erdos1011Row := ⟨[(57, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row411,n41SharedS10A5L5R253J101T4Kind0Row414,n41SharedS10A5L5R253J101T4Kind0Row415,n41SharedS10A5L5R253J101T4Kind0Row418,n41SharedS10A5L5R253J101T4Kind0Row421,n41SharedS10A5L5R253J101T4Kind0Row422,n41SharedS10A5L5R253J101T4Kind0Row426,n41SharedS10A5L5R253J101T4Kind0Row428,n41SharedS10A5L5R253J101T4Kind0Row429,n41SharedS10A5L5R253J101T4Kind0Row432,n41SharedS10A5L5R253J101T4Kind0Row437,n41SharedS10A5L5R253J101T4Kind0Row439]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk9_eq : n41SharedS10A5L5R253J101T4Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [411, 414, 415, 418, 421, 422, 426, 428, 429, 432, 437, 439] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk9, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row411_sub : n41SharedS10A5L5R253J101T4Kind0Row411 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row411_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row414_sub : n41SharedS10A5L5R253J101T4Kind0Row414 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row414_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row415_sub : n41SharedS10A5L5R253J101T4Kind0Row415 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row415_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row418_sub : n41SharedS10A5L5R253J101T4Kind0Row418 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row418_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row421_sub : n41SharedS10A5L5R253J101T4Kind0Row421 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row421_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row422_sub : n41SharedS10A5L5R253J101T4Kind0Row422 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row422_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row426_sub : n41SharedS10A5L5R253J101T4Kind0Row426 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row426_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row428_sub : n41SharedS10A5L5R253J101T4Kind0Row428 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row428_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row429_sub : n41SharedS10A5L5R253J101T4Kind0Row429 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row429_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row432_sub : n41SharedS10A5L5R253J101T4Kind0Row432 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row432_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row437_sub : n41SharedS10A5L5R253J101T4Kind0Row437 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row437_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row439_sub : n41SharedS10A5L5R253J101T4Kind0Row439 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row439_sub
end ProofLab.Erdos1011N41
