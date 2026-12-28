import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row440 : Erdos1011Row := ⟨[(67, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row443 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row446 : Erdos1011Row := ⟨[(57, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row447 : Erdos1011Row := ⟨[(67, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row453 : Erdos1011Row := ⟨[(57, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row459 : Erdos1011Row := ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row462 : Erdos1011Row := ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row464 : Erdos1011Row := ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row465 : Erdos1011Row := ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row471 : Erdos1011Row := ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row474 : Erdos1011Row := ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row477 : Erdos1011Row := ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk10 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row440,n41SharedS10A5L5R253J101T4Kind0Row443,n41SharedS10A5L5R253J101T4Kind0Row446,n41SharedS10A5L5R253J101T4Kind0Row447,n41SharedS10A5L5R253J101T4Kind0Row453,n41SharedS10A5L5R253J101T4Kind0Row459,n41SharedS10A5L5R253J101T4Kind0Row462,n41SharedS10A5L5R253J101T4Kind0Row464,n41SharedS10A5L5R253J101T4Kind0Row465,n41SharedS10A5L5R253J101T4Kind0Row471,n41SharedS10A5L5R253J101T4Kind0Row474,n41SharedS10A5L5R253J101T4Kind0Row477]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk10_eq : n41SharedS10A5L5R253J101T4Kind0Chunk10 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [440, 443, 446, 447, 453, 459, 462, 464, 465, 471, 474, 477] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk10_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk10, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk10_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row440_sub : n41SharedS10A5L5R253J101T4Kind0Row440 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row440_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row443_sub : n41SharedS10A5L5R253J101T4Kind0Row443 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row443_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row446_sub : n41SharedS10A5L5R253J101T4Kind0Row446 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row446_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row447_sub : n41SharedS10A5L5R253J101T4Kind0Row447 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row447_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row453_sub : n41SharedS10A5L5R253J101T4Kind0Row453 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row453_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row459_sub : n41SharedS10A5L5R253J101T4Kind0Row459 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row459_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row462_sub : n41SharedS10A5L5R253J101T4Kind0Row462 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row462_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row464_sub : n41SharedS10A5L5R253J101T4Kind0Row464 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row464_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row465_sub : n41SharedS10A5L5R253J101T4Kind0Row465 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row465_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row471_sub : n41SharedS10A5L5R253J101T4Kind0Row471 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row471_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row474_sub : n41SharedS10A5L5R253J101T4Kind0Row474 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row474_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row477_sub : n41SharedS10A5L5R253J101T4Kind0Row477 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk10_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row477_sub
end ProofLab.Erdos1011N41
