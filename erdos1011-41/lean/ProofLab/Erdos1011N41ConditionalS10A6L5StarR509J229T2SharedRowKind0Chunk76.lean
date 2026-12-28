import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2415 : Erdos1011Row := ⟨[(78, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2421 : Erdos1011Row := ⟨[(28, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2424 : Erdos1011Row := ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2433 : Erdos1011Row := ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2434 : Erdos1011Row := ⟨[(9, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2437 : Erdos1011Row := ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2440 : Erdos1011Row := ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2441 : Erdos1011Row := ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2442 : Erdos1011Row := ⟨[(78, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2443 : Erdos1011Row := ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2447 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2449 : Erdos1011Row := ⟨[(39, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2415,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2421,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2424,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2433,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2434,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2437,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2440,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2441,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2442,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2443,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2447,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2449]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2415, 2421, 2424, 2433, 2434, 2437, 2440, 2441, 2442, 2443, 2447, 2449] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2415_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2415 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2415_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2421_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2421 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2421_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2424_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2424 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2424_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2433_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2433 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2433_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2434_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2434 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2434_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2437_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2437 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2437_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2440_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2440 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2440_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2441_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2441 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2441_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2442_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2442 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2442_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2443_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2443 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2443_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2447_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2447 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2447_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2449_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2449 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk76_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2449_sub
end ProofLab.Erdos1011N41
