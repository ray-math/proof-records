import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row552 : Erdos1011Row := ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row554 : Erdos1011Row := ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row557 : Erdos1011Row := ⟨[(28, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row558 : Erdos1011Row := ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row562 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row564 : Erdos1011Row := ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row565 : Erdos1011Row := ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row567 : Erdos1011Row := ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row569 : Erdos1011Row := ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row571 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row573 : Erdos1011Row := ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row574 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row552,n41SharedS10A6L5StarR509J229T3Kind0Row554,n41SharedS10A6L5StarR509J229T3Kind0Row557,n41SharedS10A6L5StarR509J229T3Kind0Row558,n41SharedS10A6L5StarR509J229T3Kind0Row562,n41SharedS10A6L5StarR509J229T3Kind0Row564,n41SharedS10A6L5StarR509J229T3Kind0Row565,n41SharedS10A6L5StarR509J229T3Kind0Row567,n41SharedS10A6L5StarR509J229T3Kind0Row569,n41SharedS10A6L5StarR509J229T3Kind0Row571,n41SharedS10A6L5StarR509J229T3Kind0Row573,n41SharedS10A6L5StarR509J229T3Kind0Row574]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk13_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [552, 554, 557, 558, 562, 564, 565, 567, 569, 571, 573, 574] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk13, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row552_sub : n41SharedS10A6L5StarR509J229T3Kind0Row552 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row552_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row554_sub : n41SharedS10A6L5StarR509J229T3Kind0Row554 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row554_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row557_sub : n41SharedS10A6L5StarR509J229T3Kind0Row557 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row557_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row558_sub : n41SharedS10A6L5StarR509J229T3Kind0Row558 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row558_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row562_sub : n41SharedS10A6L5StarR509J229T3Kind0Row562 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row562_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row564_sub : n41SharedS10A6L5StarR509J229T3Kind0Row564 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row564_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row565_sub : n41SharedS10A6L5StarR509J229T3Kind0Row565 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row565_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row567_sub : n41SharedS10A6L5StarR509J229T3Kind0Row567 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row567_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row569_sub : n41SharedS10A6L5StarR509J229T3Kind0Row569 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row569_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row571_sub : n41SharedS10A6L5StarR509J229T3Kind0Row571 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row571_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row573_sub : n41SharedS10A6L5StarR509J229T3Kind0Row573 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row573_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row574_sub : n41SharedS10A6L5StarR509J229T3Kind0Row574 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row574_sub
end ProofLab.Erdos1011N41
