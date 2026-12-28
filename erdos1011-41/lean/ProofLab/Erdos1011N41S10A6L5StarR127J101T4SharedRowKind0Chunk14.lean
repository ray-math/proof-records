import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row565 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row567 : Erdos1011Row := ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row571 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row574 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row579 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row581 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row585 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row587 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row589 : Erdos1011Row := ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row590 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row592 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row598 : Erdos1011Row := ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk14 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row565,n41SharedS10A6L5StarR127J101T4Kind0Row567,n41SharedS10A6L5StarR127J101T4Kind0Row571,n41SharedS10A6L5StarR127J101T4Kind0Row574,n41SharedS10A6L5StarR127J101T4Kind0Row579,n41SharedS10A6L5StarR127J101T4Kind0Row581,n41SharedS10A6L5StarR127J101T4Kind0Row585,n41SharedS10A6L5StarR127J101T4Kind0Row587,n41SharedS10A6L5StarR127J101T4Kind0Row589,n41SharedS10A6L5StarR127J101T4Kind0Row590,n41SharedS10A6L5StarR127J101T4Kind0Row592,n41SharedS10A6L5StarR127J101T4Kind0Row598]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk14_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [565, 567, 571, 574, 579, 581, 585, 587, 589, 590, 592, 598] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk14, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row565_sub : n41SharedS10A6L5StarR127J101T4Kind0Row565 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row565_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row567_sub : n41SharedS10A6L5StarR127J101T4Kind0Row567 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row567_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row571_sub : n41SharedS10A6L5StarR127J101T4Kind0Row571 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row571_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row574_sub : n41SharedS10A6L5StarR127J101T4Kind0Row574 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row574_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row579_sub : n41SharedS10A6L5StarR127J101T4Kind0Row579 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row579_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row581_sub : n41SharedS10A6L5StarR127J101T4Kind0Row581 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row581_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row585_sub : n41SharedS10A6L5StarR127J101T4Kind0Row585 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row585_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row587_sub : n41SharedS10A6L5StarR127J101T4Kind0Row587 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row587_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row589_sub : n41SharedS10A6L5StarR127J101T4Kind0Row589 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row589_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row590_sub : n41SharedS10A6L5StarR127J101T4Kind0Row590 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row590_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row592_sub : n41SharedS10A6L5StarR127J101T4Kind0Row592 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row592_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row598_sub : n41SharedS10A6L5StarR127J101T4Kind0Row598 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row598_sub
end ProofLab.Erdos1011N41
