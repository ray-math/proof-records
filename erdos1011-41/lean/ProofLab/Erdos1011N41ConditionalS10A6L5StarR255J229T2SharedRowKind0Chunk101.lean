import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2479 : Erdos1011Row := ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2480 : Erdos1011Row := ⟨[(38, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2481 : Erdos1011Row := ⟨[(39, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2484 : Erdos1011Row := ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2485 : Erdos1011Row := ⟨[(78, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2486 : Erdos1011Row := ⟨[(79, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2489 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2490 : Erdos1011Row := ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2491 : Erdos1011Row := ⟨[(48, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2492 : Erdos1011Row := ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2494 : Erdos1011Row := ⟨[(68, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2495 : Erdos1011Row := ⟨[(69, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2479,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2480,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2481,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2484,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2485,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2486,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2489,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2490,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2491,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2492,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2494,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2495]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2479, 2480, 2481, 2484, 2485, 2486, 2489, 2490, 2491, 2492, 2494, 2495] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2479_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2479 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2479_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2480_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2480 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2480_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2481_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2481 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2481_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2484_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2484 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2484_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2485_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2485 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2485_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2486_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2486 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2486_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2489_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2489 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2489_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2490_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2490 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2490_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2491_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2491 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2491_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2492_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2492 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2492_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2494_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2494 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2494_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2495_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2495 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2495_sub
end ProofLab.Erdos1011N41
