import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row691 : Erdos1011Row := ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row693 : Erdos1011Row := ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row694 : Erdos1011Row := ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row696 : Erdos1011Row := ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row697 : Erdos1011Row := ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row700 : Erdos1011Row := ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row701 : Erdos1011Row := ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row703 : Erdos1011Row := ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row706 : Erdos1011Row := ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row707 : Erdos1011Row := ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row708 : Erdos1011Row := ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row709 : Erdos1011Row := ⟨[(38, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row691,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row693,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row694,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row696,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row697,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row700,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row701,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row703,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row706,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row707,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row708,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row709]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [691, 693, 694, 696, 697, 700, 701, 703, 706, 707, 708, 709] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row691_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row691 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row691_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row693_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row693 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row693_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row694_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row694 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row694_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row696_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row696 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row696_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row697_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row697 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row697_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row700_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row700 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row700_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row701_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row701 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row701_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row703_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row703 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row703_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row706_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row706 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row706_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row707_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row707 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row707_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row708_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row708 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row708_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row709_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row709 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row709_sub
end ProofLab.Erdos1011N41
