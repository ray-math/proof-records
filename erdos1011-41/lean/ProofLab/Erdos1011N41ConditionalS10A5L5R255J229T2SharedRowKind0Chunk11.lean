import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row457 : Erdos1011Row := ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row458 : Erdos1011Row := ⟨[(6, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row459 : Erdos1011Row := ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row460 : Erdos1011Row := ⟨[(25, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row461 : Erdos1011Row := ⟨[(26, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row462 : Erdos1011Row := ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row463 : Erdos1011Row := ⟨[(56, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row464 : Erdos1011Row := ⟨[(57, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row465 : Erdos1011Row := ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row467 : Erdos1011Row := ⟨[(35, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row468 : Erdos1011Row := ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row469 : Erdos1011Row := ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row457,n41SharedConditionalS10A5L5R255J229T2Kind0Row458,n41SharedConditionalS10A5L5R255J229T2Kind0Row459,n41SharedConditionalS10A5L5R255J229T2Kind0Row460,n41SharedConditionalS10A5L5R255J229T2Kind0Row461,n41SharedConditionalS10A5L5R255J229T2Kind0Row462,n41SharedConditionalS10A5L5R255J229T2Kind0Row463,n41SharedConditionalS10A5L5R255J229T2Kind0Row464,n41SharedConditionalS10A5L5R255J229T2Kind0Row465,n41SharedConditionalS10A5L5R255J229T2Kind0Row467,n41SharedConditionalS10A5L5R255J229T2Kind0Row468,n41SharedConditionalS10A5L5R255J229T2Kind0Row469]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [457, 458, 459, 460, 461, 462, 463, 464, 465, 467, 468, 469] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row457_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row457 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row457_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row458_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row458 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row458_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row459_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row459 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row459_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row460_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row460 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row460_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row461_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row461 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row461_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row462_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row462 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row462_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row463_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row463 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row463_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row464_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row464 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row464_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row465_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row465 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row465_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row467_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row467 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row467_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row468_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row468 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row468_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row469_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row469 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row469_sub
end ProofLab.Erdos1011N41
