import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row559 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row560 : Erdos1011Row := ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row562 : Erdos1011Row := ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row563 : Erdos1011Row := ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row564 : Erdos1011Row := ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row567 : Erdos1011Row := ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row568 : Erdos1011Row := ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row572 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row574 : Erdos1011Row := ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row575 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row577 : Erdos1011Row := ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row578 : Erdos1011Row := ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row559,n41SharedS10A5L5R127J101T4Kind0Row560,n41SharedS10A5L5R127J101T4Kind0Row562,n41SharedS10A5L5R127J101T4Kind0Row563,n41SharedS10A5L5R127J101T4Kind0Row564,n41SharedS10A5L5R127J101T4Kind0Row567,n41SharedS10A5L5R127J101T4Kind0Row568,n41SharedS10A5L5R127J101T4Kind0Row572,n41SharedS10A5L5R127J101T4Kind0Row574,n41SharedS10A5L5R127J101T4Kind0Row575,n41SharedS10A5L5R127J101T4Kind0Row577,n41SharedS10A5L5R127J101T4Kind0Row578]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk20_eq : n41SharedS10A5L5R127J101T4Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [559, 560, 562, 563, 564, 567, 568, 572, 574, 575, 577, 578] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk20, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row559_sub : n41SharedS10A5L5R127J101T4Kind0Row559 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row559_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row560_sub : n41SharedS10A5L5R127J101T4Kind0Row560 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row560_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row562_sub : n41SharedS10A5L5R127J101T4Kind0Row562 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row562_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row563_sub : n41SharedS10A5L5R127J101T4Kind0Row563 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row563_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row564_sub : n41SharedS10A5L5R127J101T4Kind0Row564 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row564_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row567_sub : n41SharedS10A5L5R127J101T4Kind0Row567 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row567_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row568_sub : n41SharedS10A5L5R127J101T4Kind0Row568 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row568_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row572_sub : n41SharedS10A5L5R127J101T4Kind0Row572 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row572_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row574_sub : n41SharedS10A5L5R127J101T4Kind0Row574 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row574_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row575_sub : n41SharedS10A5L5R127J101T4Kind0Row575 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row575_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row577_sub : n41SharedS10A5L5R127J101T4Kind0Row577 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row577_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row578_sub : n41SharedS10A5L5R127J101T4Kind0Row578 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row578_sub
end ProofLab.Erdos1011N41
