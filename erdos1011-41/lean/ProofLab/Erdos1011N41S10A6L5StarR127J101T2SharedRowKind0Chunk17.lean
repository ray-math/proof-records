import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row458 : Erdos1011Row := ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row459 : Erdos1011Row := ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row461 : Erdos1011Row := ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row462 : Erdos1011Row := ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row464 : Erdos1011Row := ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row467 : Erdos1011Row := ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row468 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row469 : Erdos1011Row := ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row470 : Erdos1011Row := ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row472 : Erdos1011Row := ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row473 : Erdos1011Row := ⟨[(67, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row476 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk17 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row458,n41SharedS10A6L5StarR127J101T2Kind0Row459,n41SharedS10A6L5StarR127J101T2Kind0Row461,n41SharedS10A6L5StarR127J101T2Kind0Row462,n41SharedS10A6L5StarR127J101T2Kind0Row464,n41SharedS10A6L5StarR127J101T2Kind0Row467,n41SharedS10A6L5StarR127J101T2Kind0Row468,n41SharedS10A6L5StarR127J101T2Kind0Row469,n41SharedS10A6L5StarR127J101T2Kind0Row470,n41SharedS10A6L5StarR127J101T2Kind0Row472,n41SharedS10A6L5StarR127J101T2Kind0Row473,n41SharedS10A6L5StarR127J101T2Kind0Row476]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk17_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [458, 459, 461, 462, 464, 467, 468, 469, 470, 472, 473, 476] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk17, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk17_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row458_sub : n41SharedS10A6L5StarR127J101T2Kind0Row458 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row458_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row459_sub : n41SharedS10A6L5StarR127J101T2Kind0Row459 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row459_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row461_sub : n41SharedS10A6L5StarR127J101T2Kind0Row461 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row461_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row462_sub : n41SharedS10A6L5StarR127J101T2Kind0Row462 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row462_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row464_sub : n41SharedS10A6L5StarR127J101T2Kind0Row464 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row464_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row467_sub : n41SharedS10A6L5StarR127J101T2Kind0Row467 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row467_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row468_sub : n41SharedS10A6L5StarR127J101T2Kind0Row468 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row468_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row469_sub : n41SharedS10A6L5StarR127J101T2Kind0Row469 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row469_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row470_sub : n41SharedS10A6L5StarR127J101T2Kind0Row470 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row470_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row472_sub : n41SharedS10A6L5StarR127J101T2Kind0Row472 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row472_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row473_sub : n41SharedS10A6L5StarR127J101T2Kind0Row473 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row473_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row476_sub : n41SharedS10A6L5StarR127J101T2Kind0Row476 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row476_sub
end ProofLab.Erdos1011N41
