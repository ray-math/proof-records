import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2540 : Erdos1011Row := ⟨[(79, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2541 : Erdos1011Row := ⟨[(89, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2545 : Erdos1011Row := ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2546 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2547 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2549 : Erdos1011Row := ⟨[(57, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2550 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2551 : Erdos1011Row := ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2552 : Erdos1011Row := ⟨[(67, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2553 : Erdos1011Row := ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2554 : Erdos1011Row := ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2555 : Erdos1011Row := ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk114 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2540,n41SharedS10A6L5StarR127J101T3Kind0Row2541,n41SharedS10A6L5StarR127J101T3Kind0Row2545,n41SharedS10A6L5StarR127J101T3Kind0Row2546,n41SharedS10A6L5StarR127J101T3Kind0Row2547,n41SharedS10A6L5StarR127J101T3Kind0Row2549,n41SharedS10A6L5StarR127J101T3Kind0Row2550,n41SharedS10A6L5StarR127J101T3Kind0Row2551,n41SharedS10A6L5StarR127J101T3Kind0Row2552,n41SharedS10A6L5StarR127J101T3Kind0Row2553,n41SharedS10A6L5StarR127J101T3Kind0Row2554,n41SharedS10A6L5StarR127J101T3Kind0Row2555]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk114_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk114 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2540, 2541, 2545, 2546, 2547, 2549, 2550, 2551, 2552, 2553, 2554, 2555] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk114, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk114_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2540_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2540 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2540_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2541_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2541 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2541_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2545_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2545 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2545_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2546_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2546 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2546_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2547_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2547 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2547_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2549_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2549 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2549_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2550_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2550 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2550_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2551_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2551 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2551_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2552_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2552 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2552_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2553_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2553 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2553_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2554_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2554 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2554_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2555_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2555 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk114_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2555_sub
end ProofLab.Erdos1011N41
