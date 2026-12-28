import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row564 : Erdos1011Row := ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row565 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row567 : Erdos1011Row := ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row569 : Erdos1011Row := ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row571 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row574 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row576 : Erdos1011Row := ⟨[(58, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row579 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row581 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row583 : Erdos1011Row := ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row585 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row586 : Erdos1011Row := ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row564,n41SharedS10A6L5StarR127J101T2Kind0Row565,n41SharedS10A6L5StarR127J101T2Kind0Row567,n41SharedS10A6L5StarR127J101T2Kind0Row569,n41SharedS10A6L5StarR127J101T2Kind0Row571,n41SharedS10A6L5StarR127J101T2Kind0Row574,n41SharedS10A6L5StarR127J101T2Kind0Row576,n41SharedS10A6L5StarR127J101T2Kind0Row579,n41SharedS10A6L5StarR127J101T2Kind0Row581,n41SharedS10A6L5StarR127J101T2Kind0Row583,n41SharedS10A6L5StarR127J101T2Kind0Row585,n41SharedS10A6L5StarR127J101T2Kind0Row586]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk21_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [564, 565, 567, 569, 571, 574, 576, 579, 581, 583, 585, 586] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk21, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row564_sub : n41SharedS10A6L5StarR127J101T2Kind0Row564 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row564_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row565_sub : n41SharedS10A6L5StarR127J101T2Kind0Row565 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row565_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row567_sub : n41SharedS10A6L5StarR127J101T2Kind0Row567 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row567_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row569_sub : n41SharedS10A6L5StarR127J101T2Kind0Row569 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row569_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row571_sub : n41SharedS10A6L5StarR127J101T2Kind0Row571 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row571_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row574_sub : n41SharedS10A6L5StarR127J101T2Kind0Row574 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row574_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row576_sub : n41SharedS10A6L5StarR127J101T2Kind0Row576 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row576_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row579_sub : n41SharedS10A6L5StarR127J101T2Kind0Row579 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row579_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row581_sub : n41SharedS10A6L5StarR127J101T2Kind0Row581 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row581_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row583_sub : n41SharedS10A6L5StarR127J101T2Kind0Row583 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row583_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row585_sub : n41SharedS10A6L5StarR127J101T2Kind0Row585 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row585_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row586_sub : n41SharedS10A6L5StarR127J101T2Kind0Row586 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row586_sub
end ProofLab.Erdos1011N41
