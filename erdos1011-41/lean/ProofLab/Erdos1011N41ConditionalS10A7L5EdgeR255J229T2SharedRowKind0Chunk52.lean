import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2452 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2453 : Erdos1011Row := ⟨[(37, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2455 : Erdos1011Row := ⟨[(39, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2464 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2465 : Erdos1011Row := ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2468 : Erdos1011Row := ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2469 : Erdos1011Row := ⟨[(37, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2470 : Erdos1011Row := ⟨[(38, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2471 : Erdos1011Row := ⟨[(39, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2479 : Erdos1011Row := ⟨[(46, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2480 : Erdos1011Row := ⟨[(47, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2482 : Erdos1011Row := ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2452,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2453,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2455,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2464,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2465,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2468,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2469,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2470,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2471,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2479,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2480,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2482]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2452, 2453, 2455, 2464, 2465, 2468, 2469, 2470, 2471, 2479, 2480, 2482] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2452_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2452 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2452_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2453_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2453 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2453_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2455_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2455 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2455_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2464_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2464 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2464_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2465_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2465 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2465_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2468_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2468 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2468_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2469_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2469 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2469_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2470_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2470 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2470_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2471_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2471 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2471_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2479_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2479 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2479_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2480_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2480 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2480_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2482_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2482 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2482_sub
end ProofLab.Erdos1011N41
