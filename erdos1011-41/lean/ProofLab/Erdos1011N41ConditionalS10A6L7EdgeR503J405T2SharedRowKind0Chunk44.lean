import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1369 : Erdos1011Row := ⟨[(17, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1370 : Erdos1011Row := ⟨[(18, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1373 : Erdos1011Row := ⟨[(37, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1374 : Erdos1011Row := ⟨[(38, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1376 : Erdos1011Row := ⟨[(57, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1377 : Erdos1011Row := ⟨[(58, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1378 : Erdos1011Row := ⟨[(59, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1383 : Erdos1011Row := ⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1384 : Erdos1011Row := ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1385 : Erdos1011Row := ⟨[(69, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1390 : Erdos1011Row := ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1391 : Erdos1011Row := ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1369,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1370,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1373,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1374,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1376,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1377,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1378,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1383,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1384,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1385,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1390,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1391]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1369, 1370, 1373, 1374, 1376, 1377, 1378, 1383, 1384, 1385, 1390, 1391] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1369_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1369 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1369_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1370_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1370 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1370_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1373_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1373 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1373_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1374_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1374 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1374_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1376_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1376 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1376_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1377_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1377 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1377_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1378_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1378 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1378_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1383_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1383 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1383_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1384_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1384 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1384_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1385_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1385 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1385_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1390_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1390 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1390_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1391_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1391 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk44_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1391_sub
end ProofLab.Erdos1011N41
