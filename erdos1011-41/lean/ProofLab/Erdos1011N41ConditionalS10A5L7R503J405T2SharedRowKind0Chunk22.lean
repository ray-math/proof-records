import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row664 : Erdos1011Row := ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row666 : Erdos1011Row := ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row669 : Erdos1011Row := ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row670 : Erdos1011Row := ⟨[(49, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row674 : Erdos1011Row := ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row676 : Erdos1011Row := ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row677 : Erdos1011Row := ⟨[(49, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row678 : Erdos1011Row := ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row679 : Erdos1011Row := ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row681 : Erdos1011Row := ⟨[(5, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row682 : Erdos1011Row := ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row683 : Erdos1011Row := ⟨[(59, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row664,n41SharedConditionalS10A5L7R503J405T2Kind0Row666,n41SharedConditionalS10A5L7R503J405T2Kind0Row669,n41SharedConditionalS10A5L7R503J405T2Kind0Row670,n41SharedConditionalS10A5L7R503J405T2Kind0Row674,n41SharedConditionalS10A5L7R503J405T2Kind0Row676,n41SharedConditionalS10A5L7R503J405T2Kind0Row677,n41SharedConditionalS10A5L7R503J405T2Kind0Row678,n41SharedConditionalS10A5L7R503J405T2Kind0Row679,n41SharedConditionalS10A5L7R503J405T2Kind0Row681,n41SharedConditionalS10A5L7R503J405T2Kind0Row682,n41SharedConditionalS10A5L7R503J405T2Kind0Row683]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [664, 666, 669, 670, 674, 676, 677, 678, 679, 681, 682, 683] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row664_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row664 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row664_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row666_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row666 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row666_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row669_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row669 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row669_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row670_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row670 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row670_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row674_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row674 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row674_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row676_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row676 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row676_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row677_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row677 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row677_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row678_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row678 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row678_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row679_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row679 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row679_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row681_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row681 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row681_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row682_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row682 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row682_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row683_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row683 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row683_sub
end ProofLab.Erdos1011N41
