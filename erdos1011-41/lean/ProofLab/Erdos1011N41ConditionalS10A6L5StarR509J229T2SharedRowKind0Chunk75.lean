import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2379 : Erdos1011Row := ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2381 : Erdos1011Row := ⟨[(48, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2382 : Erdos1011Row := ⟨[(49, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2384 : Erdos1011Row := ⟨[(58, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2386 : Erdos1011Row := ⟨[(78, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2399 : Erdos1011Row := ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2402 : Erdos1011Row := ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2404 : Erdos1011Row := ⟨[(78, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2408 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2409 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2413 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2414 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2379,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2381,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2382,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2384,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2386,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2399,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2402,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2404,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2408,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2409,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2413,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2414]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2379, 2381, 2382, 2384, 2386, 2399, 2402, 2404, 2408, 2409, 2413, 2414] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2379_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2379 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2379_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2381_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2381 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2381_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2382_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2382 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2382_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2384_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2384 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2384_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2386_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2386 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2386_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2399_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2399 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2399_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2402_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2402 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2402_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2404_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2404 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2404_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2408_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2408 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2408_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2409_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2409 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2409_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2413_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2413 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2413_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2414_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2414 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk75_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2414_sub
end ProofLab.Erdos1011N41
