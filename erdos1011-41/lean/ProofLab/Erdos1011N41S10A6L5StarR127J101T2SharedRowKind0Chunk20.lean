import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row513 : Erdos1011Row := ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row523 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row528 : Erdos1011Row := ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row529 : Erdos1011Row := ⟨[(8, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row538 : Erdos1011Row := ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row540 : Erdos1011Row := ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row543 : Erdos1011Row := ⟨[(28, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row544 : Erdos1011Row := ⟨[(48, (1 : Int)), (376, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row549 : Erdos1011Row := ⟨[(8, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row552 : Erdos1011Row := ⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row554 : Erdos1011Row := ⟨[(58, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row562 : Erdos1011Row := ⟨[(8, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row513,n41SharedS10A6L5StarR127J101T2Kind0Row523,n41SharedS10A6L5StarR127J101T2Kind0Row528,n41SharedS10A6L5StarR127J101T2Kind0Row529,n41SharedS10A6L5StarR127J101T2Kind0Row538,n41SharedS10A6L5StarR127J101T2Kind0Row540,n41SharedS10A6L5StarR127J101T2Kind0Row543,n41SharedS10A6L5StarR127J101T2Kind0Row544,n41SharedS10A6L5StarR127J101T2Kind0Row549,n41SharedS10A6L5StarR127J101T2Kind0Row552,n41SharedS10A6L5StarR127J101T2Kind0Row554,n41SharedS10A6L5StarR127J101T2Kind0Row562]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk20_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [513, 523, 528, 529, 538, 540, 543, 544, 549, 552, 554, 562] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk20, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row513_sub : n41SharedS10A6L5StarR127J101T2Kind0Row513 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row513_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row523_sub : n41SharedS10A6L5StarR127J101T2Kind0Row523 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row523_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row528_sub : n41SharedS10A6L5StarR127J101T2Kind0Row528 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row528_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row529_sub : n41SharedS10A6L5StarR127J101T2Kind0Row529 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row529_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row538_sub : n41SharedS10A6L5StarR127J101T2Kind0Row538 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row538_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row540_sub : n41SharedS10A6L5StarR127J101T2Kind0Row540 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row540_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row543_sub : n41SharedS10A6L5StarR127J101T2Kind0Row543 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row543_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row544_sub : n41SharedS10A6L5StarR127J101T2Kind0Row544 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row544_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row549_sub : n41SharedS10A6L5StarR127J101T2Kind0Row549 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row549_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row552_sub : n41SharedS10A6L5StarR127J101T2Kind0Row552 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row552_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row554_sub : n41SharedS10A6L5StarR127J101T2Kind0Row554 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row554_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row562_sub : n41SharedS10A6L5StarR127J101T2Kind0Row562 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row562_sub
end ProofLab.Erdos1011N41
