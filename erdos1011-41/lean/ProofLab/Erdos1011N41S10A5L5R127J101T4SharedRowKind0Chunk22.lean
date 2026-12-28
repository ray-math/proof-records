import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row596 : Erdos1011Row := ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row597 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row599 : Erdos1011Row := ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row600 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row603 : Erdos1011Row := ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row604 : Erdos1011Row := ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row608 : Erdos1011Row := ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row609 : Erdos1011Row := ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row610 : Erdos1011Row := ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row611 : Erdos1011Row := ⟨[(58, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row616 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row617 : Erdos1011Row := ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk22 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row596,n41SharedS10A5L5R127J101T4Kind0Row597,n41SharedS10A5L5R127J101T4Kind0Row599,n41SharedS10A5L5R127J101T4Kind0Row600,n41SharedS10A5L5R127J101T4Kind0Row603,n41SharedS10A5L5R127J101T4Kind0Row604,n41SharedS10A5L5R127J101T4Kind0Row608,n41SharedS10A5L5R127J101T4Kind0Row609,n41SharedS10A5L5R127J101T4Kind0Row610,n41SharedS10A5L5R127J101T4Kind0Row611,n41SharedS10A5L5R127J101T4Kind0Row616,n41SharedS10A5L5R127J101T4Kind0Row617]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk22_eq : n41SharedS10A5L5R127J101T4Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [596, 597, 599, 600, 603, 604, 608, 609, 610, 611, 616, 617] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk22_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk22, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk22_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row596_sub : n41SharedS10A5L5R127J101T4Kind0Row596 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row596_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row597_sub : n41SharedS10A5L5R127J101T4Kind0Row597 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row597_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row599_sub : n41SharedS10A5L5R127J101T4Kind0Row599 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row599_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row600_sub : n41SharedS10A5L5R127J101T4Kind0Row600 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row600_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row603_sub : n41SharedS10A5L5R127J101T4Kind0Row603 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row603_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row604_sub : n41SharedS10A5L5R127J101T4Kind0Row604 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row604_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row608_sub : n41SharedS10A5L5R127J101T4Kind0Row608 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row608_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row609_sub : n41SharedS10A5L5R127J101T4Kind0Row609 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row609_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row610_sub : n41SharedS10A5L5R127J101T4Kind0Row610 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row610_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row611_sub : n41SharedS10A5L5R127J101T4Kind0Row611 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row611_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row616_sub : n41SharedS10A5L5R127J101T4Kind0Row616 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row616_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row617_sub : n41SharedS10A5L5R127J101T4Kind0Row617 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row617_sub
end ProofLab.Erdos1011N41
