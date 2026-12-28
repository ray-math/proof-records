import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row509 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row511 : Erdos1011Row := ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row512 : Erdos1011Row := ⟨[(67, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row517 : Erdos1011Row := ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row518 : Erdos1011Row := ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row519 : Erdos1011Row := ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row520 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row522 : Erdos1011Row := ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row523 : Erdos1011Row := ⟨[(67, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row526 : Erdos1011Row := ⟨[(8, (1 : Int)), (357, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row528 : Erdos1011Row := ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row533 : Erdos1011Row := ⟨[(8, (1 : Int)), (361, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk20 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row509,n41SharedS10A5L5R127J101T3Kind0Row511,n41SharedS10A5L5R127J101T3Kind0Row512,n41SharedS10A5L5R127J101T3Kind0Row517,n41SharedS10A5L5R127J101T3Kind0Row518,n41SharedS10A5L5R127J101T3Kind0Row519,n41SharedS10A5L5R127J101T3Kind0Row520,n41SharedS10A5L5R127J101T3Kind0Row522,n41SharedS10A5L5R127J101T3Kind0Row523,n41SharedS10A5L5R127J101T3Kind0Row526,n41SharedS10A5L5R127J101T3Kind0Row528,n41SharedS10A5L5R127J101T3Kind0Row533]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk20_eq : n41SharedS10A5L5R127J101T3Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [509, 511, 512, 517, 518, 519, 520, 522, 523, 526, 528, 533] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk20_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk20, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk20_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row509_sub : n41SharedS10A5L5R127J101T3Kind0Row509 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row509_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row511_sub : n41SharedS10A5L5R127J101T3Kind0Row511 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row511_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row512_sub : n41SharedS10A5L5R127J101T3Kind0Row512 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row512_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row517_sub : n41SharedS10A5L5R127J101T3Kind0Row517 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row517_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row518_sub : n41SharedS10A5L5R127J101T3Kind0Row518 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row518_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row519_sub : n41SharedS10A5L5R127J101T3Kind0Row519 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row519_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row520_sub : n41SharedS10A5L5R127J101T3Kind0Row520 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row520_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row522_sub : n41SharedS10A5L5R127J101T3Kind0Row522 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row522_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row523_sub : n41SharedS10A5L5R127J101T3Kind0Row523 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row523_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row526_sub : n41SharedS10A5L5R127J101T3Kind0Row526 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row526_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row528_sub : n41SharedS10A5L5R127J101T3Kind0Row528 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row528_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row533_sub : n41SharedS10A5L5R127J101T3Kind0Row533 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row533_sub
end ProofLab.Erdos1011N41
