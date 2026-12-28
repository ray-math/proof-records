import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2442 : Erdos1011Row := ⟨[(78, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2443 : Erdos1011Row := ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2444 : Erdos1011Row := ⟨[(89, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2446 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2447 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2448 : Erdos1011Row := ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2449 : Erdos1011Row := ⟨[(39, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2452 : Erdos1011Row := ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2453 : Erdos1011Row := ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2454 : Erdos1011Row := ⟨[(79, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2457 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2460 : Erdos1011Row := ⟨[(8, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2442,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2443,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2444,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2446,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2447,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2448,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2449,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2452,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2453,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2454,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2457,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2460]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2442, 2443, 2444, 2446, 2447, 2448, 2449, 2452, 2453, 2454, 2457, 2460] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2442_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2442 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2442_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2443_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2443 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2443_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2444_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2444 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2444_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2446_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2446 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2446_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2447_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2447 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2447_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2448_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2448 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2448_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2449_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2449 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2449_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2452_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2452 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2452_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2453_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2453 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2453_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2454_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2454 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2454_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2457_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2457 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2457_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2460_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2460 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk99_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2460_sub
end ProofLab.Erdos1011N41
