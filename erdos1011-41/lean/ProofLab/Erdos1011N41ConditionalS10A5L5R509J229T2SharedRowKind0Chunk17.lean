import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row625 : Erdos1011Row := ⟨[(68, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row629 : Erdos1011Row := ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row631 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row632 : Erdos1011Row := ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row634 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row636 : Erdos1011Row := ⟨[(68, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row638 : Erdos1011Row := ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row640 : Erdos1011Row := ⟨[(8, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row641 : Erdos1011Row := ⟨[(36, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row643 : Erdos1011Row := ⟨[(68, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row646 : Erdos1011Row := ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row648 : Erdos1011Row := ⟨[(36, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row625,n41SharedConditionalS10A5L5R509J229T2Kind0Row629,n41SharedConditionalS10A5L5R509J229T2Kind0Row631,n41SharedConditionalS10A5L5R509J229T2Kind0Row632,n41SharedConditionalS10A5L5R509J229T2Kind0Row634,n41SharedConditionalS10A5L5R509J229T2Kind0Row636,n41SharedConditionalS10A5L5R509J229T2Kind0Row638,n41SharedConditionalS10A5L5R509J229T2Kind0Row640,n41SharedConditionalS10A5L5R509J229T2Kind0Row641,n41SharedConditionalS10A5L5R509J229T2Kind0Row643,n41SharedConditionalS10A5L5R509J229T2Kind0Row646,n41SharedConditionalS10A5L5R509J229T2Kind0Row648]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [625, 629, 631, 632, 634, 636, 638, 640, 641, 643, 646, 648] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row625_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row625 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row625_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row629_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row629 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row629_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row631_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row631 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row631_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row632_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row632 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row632_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row634_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row634 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row634_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row636_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row636 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row636_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row638_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row638 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row638_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row640_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row640 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row640_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row641_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row641 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row641_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row643_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row643 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row643_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row646_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row646 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row646_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row648_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row648 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row648_sub
end ProofLab.Erdos1011N41
