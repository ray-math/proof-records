import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2350 : Erdos1011Row := ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2352 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2354 : Erdos1011Row := ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2359 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2360 : Erdos1011Row := ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2363 : Erdos1011Row := ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2364 : Erdos1011Row := ⟨[(47, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2365 : Erdos1011Row := ⟨[(48, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2366 : Erdos1011Row := ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2368 : Erdos1011Row := ⟨[(58, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2370 : Erdos1011Row := ⟨[(78, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2377 : Erdos1011Row := ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2350,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2352,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2354,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2359,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2360,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2363,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2364,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2365,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2366,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2368,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2370,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2377]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2350, 2352, 2354, 2359, 2360, 2363, 2364, 2365, 2366, 2368, 2370, 2377] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2350_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2350 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2350_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2352_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2352 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2352_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2354_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2354 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2354_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2359_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2359 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2359_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2360_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2360 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2360_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2363_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2363 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2363_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2364_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2364 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2364_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2365_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2365 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2365_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2366_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2366 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2366_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2368_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2368 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2368_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2370_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2370 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2370_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2377_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2377 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk74_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2377_sub
end ProofLab.Erdos1011N41
