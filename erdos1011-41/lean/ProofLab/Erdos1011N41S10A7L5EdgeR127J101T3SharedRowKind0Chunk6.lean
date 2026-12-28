import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row485 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row513 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row518 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row519 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row528 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row539 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row552 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row561 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row563 : Erdos1011Row := ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row564 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row569 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row579 : Erdos1011Row := ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row485,n41SharedS10A7L5EdgeR127J101T3Kind0Row513,n41SharedS10A7L5EdgeR127J101T3Kind0Row518,n41SharedS10A7L5EdgeR127J101T3Kind0Row519,n41SharedS10A7L5EdgeR127J101T3Kind0Row528,n41SharedS10A7L5EdgeR127J101T3Kind0Row539,n41SharedS10A7L5EdgeR127J101T3Kind0Row552,n41SharedS10A7L5EdgeR127J101T3Kind0Row561,n41SharedS10A7L5EdgeR127J101T3Kind0Row563,n41SharedS10A7L5EdgeR127J101T3Kind0Row564,n41SharedS10A7L5EdgeR127J101T3Kind0Row569,n41SharedS10A7L5EdgeR127J101T3Kind0Row579]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [485, 513, 518, 519, 528, 539, 552, 561, 563, 564, 569, 579] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row485_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row485 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row485_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row513_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row513 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row513_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row518_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row518 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row518_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row519_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row519 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row519_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row528_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row528 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row528_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row539_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row539 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row539_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row552_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row552 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row552_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row561_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row561 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row561_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row563_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row563 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row563_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row564_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row564 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row564_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row569_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row569 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row569_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row579_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row579 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row579_sub
end ProofLab.Erdos1011N41
