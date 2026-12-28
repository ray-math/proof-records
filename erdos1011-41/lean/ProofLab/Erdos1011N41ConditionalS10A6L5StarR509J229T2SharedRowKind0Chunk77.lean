import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2451 : Erdos1011Row := ⟨[(68, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2453 : Erdos1011Row := ⟨[(78, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2457 : Erdos1011Row := ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2460 : Erdos1011Row := ⟨[(8, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2462 : Erdos1011Row := ⟨[(36, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2463 : Erdos1011Row := ⟨[(37, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2465 : Erdos1011Row := ⟨[(39, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2467 : Erdos1011Row := ⟨[(68, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2469 : Erdos1011Row := ⟨[(78, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2474 : Erdos1011Row := ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2475 : Erdos1011Row := ⟨[(17, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2478 : Erdos1011Row := ⟨[(36, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2451,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2453,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2457,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2460,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2462,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2463,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2465,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2467,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2469,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2474,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2475,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2478]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2451, 2453, 2457, 2460, 2462, 2463, 2465, 2467, 2469, 2474, 2475, 2478] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2451_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2451 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2451_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2453_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2453 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2453_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2457_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2457 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2457_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2460_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2460 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2460_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2462_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2462 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2462_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2463_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2463 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2463_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2465_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2465 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2465_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2467_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2467 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2467_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2469_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2469 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2469_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2474_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2474 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2474_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2475_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2475 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2475_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2478_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2478 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2478_sub
end ProofLab.Erdos1011N41
