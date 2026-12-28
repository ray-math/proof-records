import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1345 : Erdos1011Row := ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1346 : Erdos1011Row := ⟨[(39, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1348 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1349 : Erdos1011Row := ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1351 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1353 : Erdos1011Row := ⟨[(49, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1355 : Erdos1011Row := ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1356 : Erdos1011Row := ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1358 : Erdos1011Row := ⟨[(14, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1359 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1360 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1362 : Erdos1011Row := ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1345,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1346,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1348,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1349,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1351,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1353,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1355,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1356,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1358,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1359,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1360,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1362]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1345, 1346, 1348, 1349, 1351, 1353, 1355, 1356, 1358, 1359, 1360, 1362] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1345_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1345 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1345_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1346_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1346 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1346_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1348_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1348 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1348_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1349_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1349 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1349_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1351_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1351 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1351_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1353_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1353 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1353_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1355_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1355 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1355_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1356_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1356 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1356_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1358_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1358 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1358_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1359_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1359 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1359_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1360_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1360 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1360_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1362_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1362 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk48_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1362_sub
end ProofLab.Erdos1011N41
