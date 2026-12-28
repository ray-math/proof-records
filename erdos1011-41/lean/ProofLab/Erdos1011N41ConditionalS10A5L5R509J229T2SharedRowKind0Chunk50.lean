import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1432 : Erdos1011Row := ⟨[(45, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1436 : Erdos1011Row := ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1437 : Erdos1011Row := ⟨[(79, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1440 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1441 : Erdos1011Row := ⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1443 : Erdos1011Row := ⟨[(45, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1444 : Erdos1011Row := ⟨[(47, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1447 : Erdos1011Row := ⟨[(59, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1448 : Erdos1011Row := ⟨[(79, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1453 : Erdos1011Row := ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1454 : Erdos1011Row := ⟨[(45, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1458 : Erdos1011Row := ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1432,n41SharedConditionalS10A5L5R509J229T2Kind0Row1436,n41SharedConditionalS10A5L5R509J229T2Kind0Row1437,n41SharedConditionalS10A5L5R509J229T2Kind0Row1440,n41SharedConditionalS10A5L5R509J229T2Kind0Row1441,n41SharedConditionalS10A5L5R509J229T2Kind0Row1443,n41SharedConditionalS10A5L5R509J229T2Kind0Row1444,n41SharedConditionalS10A5L5R509J229T2Kind0Row1447,n41SharedConditionalS10A5L5R509J229T2Kind0Row1448,n41SharedConditionalS10A5L5R509J229T2Kind0Row1453,n41SharedConditionalS10A5L5R509J229T2Kind0Row1454,n41SharedConditionalS10A5L5R509J229T2Kind0Row1458]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1432, 1436, 1437, 1440, 1441, 1443, 1444, 1447, 1448, 1453, 1454, 1458] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1432_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1432 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1432_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1436_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1436 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1436_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1437_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1437 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1437_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1440_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1440 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1440_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1441_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1441 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1441_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1443_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1443 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1443_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1444_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1444 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1444_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1447_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1447 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1447_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1448_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1448 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1448_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1453_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1453 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1453_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1454_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1454 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1454_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1458_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1458 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk50_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1458_sub
end ProofLab.Erdos1011N41
