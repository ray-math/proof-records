import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2385 : Erdos1011Row := ⟨[(6, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2386 : Erdos1011Row := ⟨[(7, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2387 : Erdos1011Row := ⟨[(25, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2388 : Erdos1011Row := ⟨[(26, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2389 : Erdos1011Row := ⟨[(27, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2390 : Erdos1011Row := ⟨[(56, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2391 : Erdos1011Row := ⟨[(57, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2392 : Erdos1011Row := ⟨[(67, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row2393 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row2385,n41SharedConditionalS10A5L5R255J229T2Kind0Row2386,n41SharedConditionalS10A5L5R255J229T2Kind0Row2387,n41SharedConditionalS10A5L5R255J229T2Kind0Row2388,n41SharedConditionalS10A5L5R255J229T2Kind0Row2389,n41SharedConditionalS10A5L5R255J229T2Kind0Row2390,n41SharedConditionalS10A5L5R255J229T2Kind0Row2391,n41SharedConditionalS10A5L5R255J229T2Kind0Row2392,n41SharedConditionalS10A5L5R255J229T2Kind0Row2393]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2385_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2385 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2385_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2386_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2386 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2386_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2387_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2387 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2387_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2388_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2388 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2388_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2389_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2389 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2389_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2390_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2390 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2390_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2391_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2391 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2391_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2392_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2392 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2392_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row2393_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row2393 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row2393_sub
end ProofLab.Erdos1011N41
