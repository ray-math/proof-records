import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1364 : Erdos1011Row := ⟨[(49, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1373 : Erdos1011Row := ⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1374 : Erdos1011Row := ⟨[(46, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1375 : Erdos1011Row := ⟨[(49, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1379 : Erdos1011Row := ⟨[(740, (1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1380 : Erdos1011Row := ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1381 : Erdos1011Row := ⟨[(741, (1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1383 : Erdos1011Row := ⟨[(9, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1384 : Erdos1011Row := ⟨[(79, (1 : Int)), (741, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1385 : Erdos1011Row := ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1386 : Erdos1011Row := ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1388 : Erdos1011Row := ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1364,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1373,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1374,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1375,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1379,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1380,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1381,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1383,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1384,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1385,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1386,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1388]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [1364, 1373, 1374, 1375, 1379, 1380, 1381, 1383, 1384, 1385, 1386, 1388] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1364_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1364 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1364_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1373_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1373 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1373_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1374_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1374 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1374_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1375_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1375 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1375_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1379_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1379 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1379_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1380_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1380 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1380_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1381_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1381 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1381_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1383_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1383 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1383_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1384_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1384 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1384_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1385_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1385 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1385_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1386_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1386 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1386_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1388_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1388 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row1388_sub
end ProofLab.Erdos1011N41
