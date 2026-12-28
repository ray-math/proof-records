import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2556 : Erdos1011Row := ⟨[(79, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2557 : Erdos1011Row := ⟨[(89, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2559 : Erdos1011Row := ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2560 : Erdos1011Row := ⟨[(16, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2561 : Erdos1011Row := ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2567 : Erdos1011Row := ⟨[(59, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2570 : Erdos1011Row := ⟨[(69, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2571 : Erdos1011Row := ⟨[(78, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2572 : Erdos1011Row := ⟨[(79, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2578 : Erdos1011Row := ⟨[(28, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2579 : Erdos1011Row := ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2582 : Erdos1011Row := ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2556,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2557,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2559,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2560,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2561,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2567,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2570,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2571,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2572,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2578,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2579,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2582]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2556, 2557, 2559, 2560, 2561, 2567, 2570, 2571, 2572, 2578, 2579, 2582] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2556_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2556 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2556_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2557_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2557 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2557_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2559_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2559 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2559_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2560_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2560 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2560_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2561_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2561 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2561_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2567_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2567 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2567_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2570_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2570 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2570_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2571_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2571 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2571_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2572_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2572 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2572_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2578_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2578 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2578_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2579_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2579 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2579_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2582_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2582 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk105_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2582_sub
end ProofLab.Erdos1011N41
