import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row790 : Erdos1011Row := ⟨[(17, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row792 : Erdos1011Row := ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row794 : Erdos1011Row := ⟨[(79, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row798 : Erdos1011Row := ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row802 : Erdos1011Row := ⟨[(9, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row804 : Erdos1011Row := ⟨[(49, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row805 : Erdos1011Row := ⟨[(79, (1 : Int)), (757, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row807 : Erdos1011Row := ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row808 : Erdos1011Row := ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row811 : Erdos1011Row := ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row812 : Erdos1011Row := ⟨[(79, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row816 : Erdos1011Row := ⟨[(29, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row790,n41SharedConditionalS10A5L7R503J405T2Kind0Row792,n41SharedConditionalS10A5L7R503J405T2Kind0Row794,n41SharedConditionalS10A5L7R503J405T2Kind0Row798,n41SharedConditionalS10A5L7R503J405T2Kind0Row802,n41SharedConditionalS10A5L7R503J405T2Kind0Row804,n41SharedConditionalS10A5L7R503J405T2Kind0Row805,n41SharedConditionalS10A5L7R503J405T2Kind0Row807,n41SharedConditionalS10A5L7R503J405T2Kind0Row808,n41SharedConditionalS10A5L7R503J405T2Kind0Row811,n41SharedConditionalS10A5L7R503J405T2Kind0Row812,n41SharedConditionalS10A5L7R503J405T2Kind0Row816]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [790, 792, 794, 798, 802, 804, 805, 807, 808, 811, 812, 816] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row790_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row790 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row790_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row792_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row792 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row792_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row794_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row794 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row794_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row798_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row798 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row798_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row802_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row802 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row802_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row804_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row804 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row804_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row805_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row805 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row805_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row807_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row807 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row807_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row808_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row808 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row808_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row811_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row811 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row811_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row812_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row812 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row812_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row816_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row816 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row816_sub
end ProofLab.Erdos1011N41
