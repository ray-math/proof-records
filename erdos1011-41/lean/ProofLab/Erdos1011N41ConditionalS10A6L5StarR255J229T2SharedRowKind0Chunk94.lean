import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2336 : Erdos1011Row := ⟨[(35, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2337 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2338 : Erdos1011Row := ⟨[(38, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2339 : Erdos1011Row := ⟨[(39, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2342 : Erdos1011Row := ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2343 : Erdos1011Row := ⟨[(78, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2344 : Erdos1011Row := ⟨[(79, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2347 : Erdos1011Row := ⟨[(45, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2348 : Erdos1011Row := ⟨[(47, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2349 : Erdos1011Row := ⟨[(48, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2350 : Erdos1011Row := ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2352 : Erdos1011Row := ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2336,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2337,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2338,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2339,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2342,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2343,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2344,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2347,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2348,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2349,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2350,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2352]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2336, 2337, 2338, 2339, 2342, 2343, 2344, 2347, 2348, 2349, 2350, 2352] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2336_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2336 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2336_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2337_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2337 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2337_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2338_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2338 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2338_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2339_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2339 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2339_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2342_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2342 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2342_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2343_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2343 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2343_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2344_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2344 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2344_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2347_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2347 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2347_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2348_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2348 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2348_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2349_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2349 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2349_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2350_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2350 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2350_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2352_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2352 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk94_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2352_sub
end ProofLab.Erdos1011N41
