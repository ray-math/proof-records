import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row494 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row495 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row497 : Erdos1011Row := ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row498 : Erdos1011Row := ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row499 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row501 : Erdos1011Row := ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row502 : Erdos1011Row := ⟨[(67, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row507 : Erdos1011Row := ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row508 : Erdos1011Row := ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row509 : Erdos1011Row := ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row510 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row512 : Erdos1011Row := ⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk19 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row494,n41SharedS10A6L5StarR127J101T2Kind0Row495,n41SharedS10A6L5StarR127J101T2Kind0Row497,n41SharedS10A6L5StarR127J101T2Kind0Row498,n41SharedS10A6L5StarR127J101T2Kind0Row499,n41SharedS10A6L5StarR127J101T2Kind0Row501,n41SharedS10A6L5StarR127J101T2Kind0Row502,n41SharedS10A6L5StarR127J101T2Kind0Row507,n41SharedS10A6L5StarR127J101T2Kind0Row508,n41SharedS10A6L5StarR127J101T2Kind0Row509,n41SharedS10A6L5StarR127J101T2Kind0Row510,n41SharedS10A6L5StarR127J101T2Kind0Row512]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk19_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [494, 495, 497, 498, 499, 501, 502, 507, 508, 509, 510, 512] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk19, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row494_sub : n41SharedS10A6L5StarR127J101T2Kind0Row494 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row494_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row495_sub : n41SharedS10A6L5StarR127J101T2Kind0Row495 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row495_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row497_sub : n41SharedS10A6L5StarR127J101T2Kind0Row497 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row497_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row498_sub : n41SharedS10A6L5StarR127J101T2Kind0Row498 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row498_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row499_sub : n41SharedS10A6L5StarR127J101T2Kind0Row499 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row499_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row501_sub : n41SharedS10A6L5StarR127J101T2Kind0Row501 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row501_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row502_sub : n41SharedS10A6L5StarR127J101T2Kind0Row502 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row502_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row507_sub : n41SharedS10A6L5StarR127J101T2Kind0Row507 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row507_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row508_sub : n41SharedS10A6L5StarR127J101T2Kind0Row508 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row508_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row509_sub : n41SharedS10A6L5StarR127J101T2Kind0Row509 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row509_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row510_sub : n41SharedS10A6L5StarR127J101T2Kind0Row510 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row510_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row512_sub : n41SharedS10A6L5StarR127J101T2Kind0Row512 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row512_sub
end ProofLab.Erdos1011N41
