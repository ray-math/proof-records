import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2554 : Erdos1011Row := ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2556 : Erdos1011Row := ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2557 : Erdos1011Row := ⟨[(89, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2559 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2560 : Erdos1011Row := ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2565 : Erdos1011Row := ⟨[(57, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2566 : Erdos1011Row := ⟨[(58, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2567 : Erdos1011Row := ⟨[(59, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2568 : Erdos1011Row := ⟨[(67, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2569 : Erdos1011Row := ⟨[(68, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2570 : Erdos1011Row := ⟨[(69, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2577 : Erdos1011Row := ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk123 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2554,n41SharedS10A6L5StarR127J101T2Kind0Row2556,n41SharedS10A6L5StarR127J101T2Kind0Row2557,n41SharedS10A6L5StarR127J101T2Kind0Row2559,n41SharedS10A6L5StarR127J101T2Kind0Row2560,n41SharedS10A6L5StarR127J101T2Kind0Row2565,n41SharedS10A6L5StarR127J101T2Kind0Row2566,n41SharedS10A6L5StarR127J101T2Kind0Row2567,n41SharedS10A6L5StarR127J101T2Kind0Row2568,n41SharedS10A6L5StarR127J101T2Kind0Row2569,n41SharedS10A6L5StarR127J101T2Kind0Row2570,n41SharedS10A6L5StarR127J101T2Kind0Row2577]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk123_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk123 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2554, 2556, 2557, 2559, 2560, 2565, 2566, 2567, 2568, 2569, 2570, 2577] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk123, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk123_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2554_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2554 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2554_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2556_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2556 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2556_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2557_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2557 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2557_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2559_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2559 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2559_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2560_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2560 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2560_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2565_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2565 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2565_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2566_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2566 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2566_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2567_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2567 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2567_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2568_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2568 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2568_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2569_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2569 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2569_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2570_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2570 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2570_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2577_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2577 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk123_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2577_sub
end ProofLab.Erdos1011N41
