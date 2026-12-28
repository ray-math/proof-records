import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1392 : Erdos1011Row := ⟨[(18, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1394 : Erdos1011Row := ⟨[(67, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1395 : Erdos1011Row := ⟨[(68, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1396 : Erdos1011Row := ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1401 : Erdos1011Row := ⟨[(26, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1405 : Erdos1011Row := ⟨[(67, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1406 : Erdos1011Row := ⟨[(68, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1407 : Erdos1011Row := ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1412 : Erdos1011Row := ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1413 : Erdos1011Row := ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1414 : Erdos1011Row := ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1416 : Erdos1011Row := ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45 : List Erdos1011Row := [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1392,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1394,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1395,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1396,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1401,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1405,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1406,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1407,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1412,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1413,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1414,n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1416]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_eq : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 2) [1392, 1394, 1395, 1396, 1401, 1405, 1406, 1407, 1412, 1413, 1414, 1416] := by
  decide +kernel
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub : ∀ r ∈ n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45, r ∈ n41ConditionalR503E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_eq] at hr
  unfold n41ConditionalR503E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1392_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1392 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1392_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1394_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1394 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1394_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1395_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1395 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1395_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1396_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1396 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1396_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1401_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1401 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1401_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1405_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1405 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1405_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1406_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1406 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1406_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1407_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1407 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1407_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1412_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1412 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1412_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1413_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1413 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1413_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1414_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1414 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1414_sub
theorem n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1416_sub : n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1416 ∈ n41ConditionalR503E15Rows := by
  apply n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Chunk45_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L7EdgeR503J405T2Kind0Row1416_sub
end ProofLab.Erdos1011N41
