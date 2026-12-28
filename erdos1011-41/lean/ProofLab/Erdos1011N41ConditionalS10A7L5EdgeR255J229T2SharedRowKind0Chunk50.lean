import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2329 : Erdos1011Row := ⟨[(39, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2337 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2338 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2340 : Erdos1011Row := ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2348 : Erdos1011Row := ⟨[(14, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2349 : Erdos1011Row := ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2350 : Erdos1011Row := ⟨[(17, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2353 : Erdos1011Row := ⟨[(45, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2354 : Erdos1011Row := ⟨[(47, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2355 : Erdos1011Row := ⟨[(48, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2356 : Erdos1011Row := ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2369 : Erdos1011Row := ⟨[(45, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2329,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2337,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2338,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2340,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2348,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2349,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2350,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2353,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2354,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2355,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2356,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2369]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [2329, 2337, 2338, 2340, 2348, 2349, 2350, 2353, 2354, 2355, 2356, 2369] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2329_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2329 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2329_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2337_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2337 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2337_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2338_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2338 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2338_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2340_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2340 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2340_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2348_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2348 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2348_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2349_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2349 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2349_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2350_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2350 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2350_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2353_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2353 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2353_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2354_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2354 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2354_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2355_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2355 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2355_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2356_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2356 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2356_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2369_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2369 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row2369_sub
end ProofLab.Erdos1011N41
