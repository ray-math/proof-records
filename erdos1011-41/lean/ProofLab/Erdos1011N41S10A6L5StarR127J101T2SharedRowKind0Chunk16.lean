import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row432 : Erdos1011Row := ⟨[(15, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row433 : Erdos1011Row := ⟨[(16, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row436 : Erdos1011Row := ⟨[(57, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row437 : Erdos1011Row := ⟨[(67, (1 : Int)), (326, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row441 : Erdos1011Row := ⟨[(27, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row443 : Erdos1011Row := ⟨[(57, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row444 : Erdos1011Row := ⟨[(67, (1 : Int)), (328, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row449 : Erdos1011Row := ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row452 : Erdos1011Row := ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row454 : Erdos1011Row := ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row455 : Erdos1011Row := ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row457 : Erdos1011Row := ⟨[(35, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk16 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row432,n41SharedS10A6L5StarR127J101T2Kind0Row433,n41SharedS10A6L5StarR127J101T2Kind0Row436,n41SharedS10A6L5StarR127J101T2Kind0Row437,n41SharedS10A6L5StarR127J101T2Kind0Row441,n41SharedS10A6L5StarR127J101T2Kind0Row443,n41SharedS10A6L5StarR127J101T2Kind0Row444,n41SharedS10A6L5StarR127J101T2Kind0Row449,n41SharedS10A6L5StarR127J101T2Kind0Row452,n41SharedS10A6L5StarR127J101T2Kind0Row454,n41SharedS10A6L5StarR127J101T2Kind0Row455,n41SharedS10A6L5StarR127J101T2Kind0Row457]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk16_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [432, 433, 436, 437, 441, 443, 444, 449, 452, 454, 455, 457] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk16, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row432_sub : n41SharedS10A6L5StarR127J101T2Kind0Row432 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row432_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row433_sub : n41SharedS10A6L5StarR127J101T2Kind0Row433 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row433_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row436_sub : n41SharedS10A6L5StarR127J101T2Kind0Row436 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row436_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row437_sub : n41SharedS10A6L5StarR127J101T2Kind0Row437 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row437_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row441_sub : n41SharedS10A6L5StarR127J101T2Kind0Row441 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row441_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row443_sub : n41SharedS10A6L5StarR127J101T2Kind0Row443 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row443_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row444_sub : n41SharedS10A6L5StarR127J101T2Kind0Row444 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row444_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row449_sub : n41SharedS10A6L5StarR127J101T2Kind0Row449 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row449_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row452_sub : n41SharedS10A6L5StarR127J101T2Kind0Row452 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row452_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row454_sub : n41SharedS10A6L5StarR127J101T2Kind0Row454 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row454_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row455_sub : n41SharedS10A6L5StarR127J101T2Kind0Row455 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row455_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row457_sub : n41SharedS10A6L5StarR127J101T2Kind0Row457 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row457_sub
end ProofLab.Erdos1011N41
