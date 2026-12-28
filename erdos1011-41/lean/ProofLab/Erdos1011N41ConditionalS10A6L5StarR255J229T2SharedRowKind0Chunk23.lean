import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row734 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row736 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row737 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row738 : Erdos1011Row := ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row747 : Erdos1011Row := ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row749 : Erdos1011Row := ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row751 : Erdos1011Row := ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row752 : Erdos1011Row := ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row757 : Erdos1011Row := ⟨[(8, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row758 : Erdos1011Row := ⟨[(78, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row760 : Erdos1011Row := ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row770 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row734,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row736,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row737,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row738,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row747,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row749,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row751,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row752,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row757,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row758,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row760,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row770]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [734, 736, 737, 738, 747, 749, 751, 752, 757, 758, 760, 770] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row734_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row734 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row734_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row736_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row736 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row736_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row737_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row737 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row737_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row738_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row738 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row738_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row747_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row747 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row747_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row749_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row749 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row749_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row751_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row751 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row751_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row752_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row752 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row752_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row757_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row757 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row757_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row758_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row758 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row758_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row760_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row760 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row760_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row770_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row770 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row770_sub
end ProofLab.Erdos1011N41
