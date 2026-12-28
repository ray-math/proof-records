import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R509J229T2Kind0Row721 : Erdos1011Row := ⟨[(58, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row722 : Erdos1011Row := ⟨[(68, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row725 : Erdos1011Row := ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row726 : Erdos1011Row := ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row728 : Erdos1011Row := ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row729 : Erdos1011Row := ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row732 : Erdos1011Row := ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row733 : Erdos1011Row := ⟨[(68, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row735 : Erdos1011Row := ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row736 : Erdos1011Row := ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row737 : Erdos1011Row := ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R509J229T2Kind0Row739 : Erdos1011Row := ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A5L5R509J229T2Kind0Row721,n41SharedConditionalS10A5L5R509J229T2Kind0Row722,n41SharedConditionalS10A5L5R509J229T2Kind0Row725,n41SharedConditionalS10A5L5R509J229T2Kind0Row726,n41SharedConditionalS10A5L5R509J229T2Kind0Row728,n41SharedConditionalS10A5L5R509J229T2Kind0Row729,n41SharedConditionalS10A5L5R509J229T2Kind0Row732,n41SharedConditionalS10A5L5R509J229T2Kind0Row733,n41SharedConditionalS10A5L5R509J229T2Kind0Row735,n41SharedConditionalS10A5L5R509J229T2Kind0Row736,n41SharedConditionalS10A5L5R509J229T2Kind0Row737,n41SharedConditionalS10A5L5R509J229T2Kind0Row739]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_eq : n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 2) [721, 722, 725, 726, 728, 729, 732, 733, 735, 736, 737, 739] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21, r ∈ n41ConditionalR509Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR509Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row721_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row721 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row721_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row722_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row722 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row722_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row725_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row725 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row725_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row726_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row726 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row726_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row728_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row728 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row728_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row729_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row729 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row729_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row732_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row732 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row732_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row733_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row733 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row733_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row735_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row735 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row735_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row736_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row736 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row736_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row737_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row737 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row737_sub
theorem n41SharedConditionalS10A5L5R509J229T2Kind0Row739_sub : n41SharedConditionalS10A5L5R509J229T2Kind0Row739 ∈ n41ConditionalR509Rows := by
  apply n41SharedConditionalS10A5L5R509J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R509J229T2Kind0Row739_sub
end ProofLab.Erdos1011N41
