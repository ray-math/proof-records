import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row571 : Erdos1011Row := ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row573 : Erdos1011Row := ⟨[(8, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row574 : Erdos1011Row := ⟨[(35, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row575 : Erdos1011Row := ⟨[(38, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row579 : Erdos1011Row := ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row581 : Erdos1011Row := ⟨[(35, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row582 : Erdos1011Row := ⟨[(38, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row583 : Erdos1011Row := ⟨[(58, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row585 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row586 : Erdos1011Row := ⟨[(48, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row587 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row589 : Erdos1011Row := ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row571,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row573,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row574,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row575,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row579,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row581,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row582,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row583,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row585,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row586,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row587,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row589]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [571, 573, 574, 575, 579, 581, 582, 583, 585, 586, 587, 589] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row571_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row571 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row571_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row573_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row573 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row573_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row574_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row574 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row574_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row575_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row575 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row575_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row579_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row579 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row579_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row581_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row581 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row581_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row582_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row582 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row582_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row583_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row583 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row583_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row585_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row585 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row585_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row586_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row586 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row586_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row587_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row587 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row587_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row589_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row589 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk17_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row589_sub
end ProofLab.Erdos1011N41
