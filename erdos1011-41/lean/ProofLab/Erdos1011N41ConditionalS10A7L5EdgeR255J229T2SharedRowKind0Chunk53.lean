import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2490 : Erdos1011Row := ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2491 : Erdos1011Row := ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2492 : Erdos1011Row := ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2495 : Erdos1011Row := ⟨[(46, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2496 : Erdos1011Row := ⟨[(47, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2497 : Erdos1011Row := ⟨[(48, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2498 : Erdos1011Row := ⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2511 : Erdos1011Row := ⟨[(46, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2512 : Erdos1011Row := ⟨[(47, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2514 : Erdos1011Row := ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2536 : Erdos1011Row := ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2537 : Erdos1011Row := ⟨[(9, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2490,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2491,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2492,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2495,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2496,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2497,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2498,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2511,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2512,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2514,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2536,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2537]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2490, 2491, 2492, 2495, 2496, 2497, 2498, 2511, 2512, 2514, 2536, 2537] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2490_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2490 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2490_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2491_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2491 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2491_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2492_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2492 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2492_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2495_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2495 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2495_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2496_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2496 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2496_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2497_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2497 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2497_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2498_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2498 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2498_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2511_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2511 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2511_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2512_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2512 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2512_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2514_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2514 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2514_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2536_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2536 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2536_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2537_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2537 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk53_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2537_sub
end ProofLab.Erdos1011N41
