import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2546 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2550 : Erdos1011Row := ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2551 : Erdos1011Row := ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2553 : Erdos1011Row := ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2555 : Erdos1011Row := ⟨[(78, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2556 : Erdos1011Row := ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2559 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2560 : Erdos1011Row := ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2561 : Erdos1011Row := ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2566 : Erdos1011Row := ⟨[(58, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2569 : Erdos1011Row := ⟨[(68, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2571 : Erdos1011Row := ⟨[(78, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2546,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2550,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2551,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2553,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2555,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2556,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2559,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2560,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2561,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2566,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2569,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2571]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2546, 2550, 2551, 2553, 2555, 2556, 2559, 2560, 2561, 2566, 2569, 2571] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2546_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2546 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2546_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2550_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2550 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2550_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2551_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2551 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2551_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2553_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2553 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2553_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2555_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2555 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2555_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2556_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2556 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2556_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2559_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2559 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2559_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2560_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2560 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2560_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2561_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2561 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2561_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2566_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2566 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2566_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2569_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2569 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2569_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2571_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2571 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk80_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2571_sub
end ProofLab.Erdos1011N41
