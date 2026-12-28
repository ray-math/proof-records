import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row650 : Erdos1011Row := ⟨[(68, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row652 : Erdos1011Row := ⟨[(46, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row653 : Erdos1011Row := ⟨[(48, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row654 : Erdos1011Row := ⟨[(68, (1 : Int)), (436, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row657 : Erdos1011Row := ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row659 : Erdos1011Row := ⟨[(46, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row660 : Erdos1011Row := ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row661 : Erdos1011Row := ⟨[(68, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row665 : Erdos1011Row := ⟨[(28, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row666 : Erdos1011Row := ⟨[(46, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row667 : Erdos1011Row := ⟨[(48, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row668 : Erdos1011Row := ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row650,n41SharedConditionalS10A5L5R509J229T2Kind0Row652,n41SharedConditionalS10A5L5R509J229T2Kind0Row653,n41SharedConditionalS10A5L5R509J229T2Kind0Row654,n41SharedConditionalS10A5L5R509J229T2Kind0Row657,n41SharedConditionalS10A5L5R509J229T2Kind0Row659,n41SharedConditionalS10A5L5R509J229T2Kind0Row660,n41SharedConditionalS10A5L5R509J229T2Kind0Row661,n41SharedConditionalS10A5L5R509J229T2Kind0Row665,n41SharedConditionalS10A5L5R509J229T2Kind0Row666,n41SharedConditionalS10A5L5R509J229T2Kind0Row667,n41SharedConditionalS10A5L5R509J229T2Kind0Row668]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [650, 652, 653, 654, 657, 659, 660, 661, 665, 666, 667, 668] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row650_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row650 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row650_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row652_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row652 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row652_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row653_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row653 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row653_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row654_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row654 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row654_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row657_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row657 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row657_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row659_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row659 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row659_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row660_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row660 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row660_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row661_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row661 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row661_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row665_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row665 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row665_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row666_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row666 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row666_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row667_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row667 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row667_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row668_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row668 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row668_sub
end ProofLab.Erdos1011N41
