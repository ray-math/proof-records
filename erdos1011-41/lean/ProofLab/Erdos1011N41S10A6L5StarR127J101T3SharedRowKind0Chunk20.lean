import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row529 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row538 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row543 : Erdos1011Row := ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row544 : Erdos1011Row := ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row549 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row550 : Erdos1011Row := ⟨[(58, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row552 : Erdos1011Row := ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row553 : Erdos1011Row := ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row554 : Erdos1011Row := ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row558 : Erdos1011Row := ⟨[(58, (1 : Int)), (392, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row562 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row564 : Erdos1011Row := ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row529,n41SharedS10A6L5StarR127J101T3Kind0Row538,n41SharedS10A6L5StarR127J101T3Kind0Row543,n41SharedS10A6L5StarR127J101T3Kind0Row544,n41SharedS10A6L5StarR127J101T3Kind0Row549,n41SharedS10A6L5StarR127J101T3Kind0Row550,n41SharedS10A6L5StarR127J101T3Kind0Row552,n41SharedS10A6L5StarR127J101T3Kind0Row553,n41SharedS10A6L5StarR127J101T3Kind0Row554,n41SharedS10A6L5StarR127J101T3Kind0Row558,n41SharedS10A6L5StarR127J101T3Kind0Row562,n41SharedS10A6L5StarR127J101T3Kind0Row564]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk20_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [529, 538, 543, 544, 549, 550, 552, 553, 554, 558, 562, 564] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk20, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row529_sub : n41SharedS10A6L5StarR127J101T3Kind0Row529 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row529_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row538_sub : n41SharedS10A6L5StarR127J101T3Kind0Row538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row538_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row543_sub : n41SharedS10A6L5StarR127J101T3Kind0Row543 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row543_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row544_sub : n41SharedS10A6L5StarR127J101T3Kind0Row544 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row544_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row549_sub : n41SharedS10A6L5StarR127J101T3Kind0Row549 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row549_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row550_sub : n41SharedS10A6L5StarR127J101T3Kind0Row550 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row550_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row552_sub : n41SharedS10A6L5StarR127J101T3Kind0Row552 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row552_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row553_sub : n41SharedS10A6L5StarR127J101T3Kind0Row553 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row553_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row554_sub : n41SharedS10A6L5StarR127J101T3Kind0Row554 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row554_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row558_sub : n41SharedS10A6L5StarR127J101T3Kind0Row558 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row558_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row562_sub : n41SharedS10A6L5StarR127J101T3Kind0Row562 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row562_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row564_sub : n41SharedS10A6L5StarR127J101T3Kind0Row564 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row564_sub
end ProofLab.Erdos1011N41
