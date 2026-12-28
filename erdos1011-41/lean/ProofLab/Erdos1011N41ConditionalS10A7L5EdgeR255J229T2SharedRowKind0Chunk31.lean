import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1410 : Erdos1011Row := ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1413 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1414 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1416 : Erdos1011Row := ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1417 : Erdos1011Row := ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1423 : Erdos1011Row := ⟨[(47, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1424 : Erdos1011Row := ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1438 : Erdos1011Row := ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1464 : Erdos1011Row := ⟨[(37, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1465 : Erdos1011Row := ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1470 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1474 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1410,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1413,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1414,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1416,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1417,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1423,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1424,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1438,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1464,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1465,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1470,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1474]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [1410, 1413, 1414, 1416, 1417, 1423, 1424, 1438, 1464, 1465, 1470, 1474] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1410_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1410 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1410_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1413_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1413 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1413_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1414_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1414 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1414_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1416_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1416 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1416_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1417_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1417 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1417_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1423_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1423 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1423_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1424_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1424 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1424_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1438_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1438 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1438_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1464_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1464 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1464_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1465_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1465 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1465_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1470_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1470 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1470_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1474_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1474 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1474_sub
end ProofLab.Erdos1011N41
