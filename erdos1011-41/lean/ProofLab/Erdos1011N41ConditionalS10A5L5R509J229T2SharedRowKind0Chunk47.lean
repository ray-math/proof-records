import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1351 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1354 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1356 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1358 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1362 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1365 : Erdos1011Row := ⟨[(79, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1368 : Erdos1011Row := ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1369 : Erdos1011Row := ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1373 : Erdos1011Row := ⟨[(9, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1375 : Erdos1011Row := ⟨[(59, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1378 : Erdos1011Row := ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1379 : Erdos1011Row := ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1351,n41SharedConditionalS10A5L5R509J229T2Kind0Row1354,n41SharedConditionalS10A5L5R509J229T2Kind0Row1356,n41SharedConditionalS10A5L5R509J229T2Kind0Row1358,n41SharedConditionalS10A5L5R509J229T2Kind0Row1362,n41SharedConditionalS10A5L5R509J229T2Kind0Row1365,n41SharedConditionalS10A5L5R509J229T2Kind0Row1368,n41SharedConditionalS10A5L5R509J229T2Kind0Row1369,n41SharedConditionalS10A5L5R509J229T2Kind0Row1373,n41SharedConditionalS10A5L5R509J229T2Kind0Row1375,n41SharedConditionalS10A5L5R509J229T2Kind0Row1378,n41SharedConditionalS10A5L5R509J229T2Kind0Row1379]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1351, 1354, 1356, 1358, 1362, 1365, 1368, 1369, 1373, 1375, 1378, 1379] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1351_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1351 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1351_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1354_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1354 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1354_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1356_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1356 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1356_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1358_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1358 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1358_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1362_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1362 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1362_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1365_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1365 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1365_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1368_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1368 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1368_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1369_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1369 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1369_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1373_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1373 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1373_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1375_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1375 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1375_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1378_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1378 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1378_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1379_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1379 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk47_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1379_sub
end ProofLab.Erdos1011N41
