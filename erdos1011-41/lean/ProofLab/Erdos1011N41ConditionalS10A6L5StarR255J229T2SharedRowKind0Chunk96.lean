import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2371 : Erdos1011Row := ⟨[(79, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2377 : Erdos1011Row := ⟨[(28, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2378 : Erdos1011Row := ⟨[(29, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2379 : Erdos1011Row := ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2380 : Erdos1011Row := ⟨[(47, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2381 : Erdos1011Row := ⟨[(48, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2382 : Erdos1011Row := ⟨[(49, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2384 : Erdos1011Row := ⟨[(58, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2385 : Erdos1011Row := ⟨[(59, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2386 : Erdos1011Row := ⟨[(78, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2387 : Erdos1011Row := ⟨[(79, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2392 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2371,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2377,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2378,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2379,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2380,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2381,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2382,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2384,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2385,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2386,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2387,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2392]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2371, 2377, 2378, 2379, 2380, 2381, 2382, 2384, 2385, 2386, 2387, 2392] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2371_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2371 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2371_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2377_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2377 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2377_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2378_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2378 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2378_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2379_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2379 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2379_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2380_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2380 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2380_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2381_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2381 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2381_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2382_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2382 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2382_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2384_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2384 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2384_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2385_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2385 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2385_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2386_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2386 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2386_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2387_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2387 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2387_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2392_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2392 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk96_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2392_sub
end ProofLab.Erdos1011N41
