import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row577 : Erdos1011Row := ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row581 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row583 : Erdos1011Row := ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row584 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row589 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row591 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row595 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row596 : Erdos1011Row := ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row597 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row600 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row602 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row609 : Erdos1011Row := ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk14 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row577,n41SharedS10A5L5R253J101T4Kind0Row581,n41SharedS10A5L5R253J101T4Kind0Row583,n41SharedS10A5L5R253J101T4Kind0Row584,n41SharedS10A5L5R253J101T4Kind0Row589,n41SharedS10A5L5R253J101T4Kind0Row591,n41SharedS10A5L5R253J101T4Kind0Row595,n41SharedS10A5L5R253J101T4Kind0Row596,n41SharedS10A5L5R253J101T4Kind0Row597,n41SharedS10A5L5R253J101T4Kind0Row600,n41SharedS10A5L5R253J101T4Kind0Row602,n41SharedS10A5L5R253J101T4Kind0Row609]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk14_eq : n41SharedS10A5L5R253J101T4Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [577, 581, 583, 584, 589, 591, 595, 596, 597, 600, 602, 609] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk14_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk14, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row577_sub : n41SharedS10A5L5R253J101T4Kind0Row577 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row577_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row581_sub : n41SharedS10A5L5R253J101T4Kind0Row581 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row581_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row583_sub : n41SharedS10A5L5R253J101T4Kind0Row583 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row583_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row584_sub : n41SharedS10A5L5R253J101T4Kind0Row584 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row584_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row589_sub : n41SharedS10A5L5R253J101T4Kind0Row589 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row589_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row591_sub : n41SharedS10A5L5R253J101T4Kind0Row591 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row591_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row595_sub : n41SharedS10A5L5R253J101T4Kind0Row595 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row595_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row596_sub : n41SharedS10A5L5R253J101T4Kind0Row596 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row596_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row597_sub : n41SharedS10A5L5R253J101T4Kind0Row597 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row597_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row600_sub : n41SharedS10A5L5R253J101T4Kind0Row600 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row600_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row602_sub : n41SharedS10A5L5R253J101T4Kind0Row602 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row602_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row609_sub : n41SharedS10A5L5R253J101T4Kind0Row609 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row609_sub
end ProofLab.Erdos1011N41
