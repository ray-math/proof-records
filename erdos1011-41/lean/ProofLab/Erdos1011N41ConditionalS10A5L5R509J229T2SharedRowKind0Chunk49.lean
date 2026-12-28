import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1408 : Erdos1011Row := ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1410 : Erdos1011Row := ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1414 : Erdos1011Row := ⟨[(35, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1415 : Erdos1011Row := ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1418 : Erdos1011Row := ⟨[(59, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1419 : Erdos1011Row := ⟨[(79, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1422 : Erdos1011Row := ⟨[(15, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1423 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1425 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1426 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1429 : Erdos1011Row := ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row1430 : Erdos1011Row := ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row1408,n41SharedConditionalS10A5L5R509J229T2Kind0Row1410,n41SharedConditionalS10A5L5R509J229T2Kind0Row1414,n41SharedConditionalS10A5L5R509J229T2Kind0Row1415,n41SharedConditionalS10A5L5R509J229T2Kind0Row1418,n41SharedConditionalS10A5L5R509J229T2Kind0Row1419,n41SharedConditionalS10A5L5R509J229T2Kind0Row1422,n41SharedConditionalS10A5L5R509J229T2Kind0Row1423,n41SharedConditionalS10A5L5R509J229T2Kind0Row1425,n41SharedConditionalS10A5L5R509J229T2Kind0Row1426,n41SharedConditionalS10A5L5R509J229T2Kind0Row1429,n41SharedConditionalS10A5L5R509J229T2Kind0Row1430]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [1408, 1410, 1414, 1415, 1418, 1419, 1422, 1423, 1425, 1426, 1429, 1430] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1408_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1408 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1408_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1410_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1410 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1410_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1414_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1414 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1414_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1415_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1415 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1415_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1418_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1418 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1418_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1419_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1419 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1419_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1422_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1422 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1422_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1423_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1423 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1423_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1425_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1425 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1425_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1426_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1426 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1426_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1429_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1429 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1429_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row1430_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row1430 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk49_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row1430_sub
end ProofLab.Erdos1011N41
