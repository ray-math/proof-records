import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row590 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row592 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row593 : Erdos1011Row := ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row598 : Erdos1011Row := ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row599 : Erdos1011Row := ⟨[(45, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row600 : Erdos1011Row := ⟨[(48, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row606 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row609 : Erdos1011Row := ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row619 : Erdos1011Row := ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row621 : Erdos1011Row := ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row622 : Erdos1011Row := ⟨[(68, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row624 : Erdos1011Row := ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row590,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row592,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row593,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row598,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row599,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row600,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row606,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row609,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row619,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row621,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row622,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row624]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [590, 592, 593, 598, 599, 600, 606, 609, 619, 621, 622, 624] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row590_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row590 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row590_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row592_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row592 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row592_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row593_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row593 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row593_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row598_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row598 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row598_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row599_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row599 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row599_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row600_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row600 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row600_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row606_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row606 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row606_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row609_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row609 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row609_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row619_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row619 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row619_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row621_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row621 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row621_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row622_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row622 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row622_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row624_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row624 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row624_sub
end ProofLab.Erdos1011N41
