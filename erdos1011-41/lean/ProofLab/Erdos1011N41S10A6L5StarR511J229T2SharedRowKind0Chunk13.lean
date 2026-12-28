import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row585 : Erdos1011Row := ⟨[(45, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row587 : Erdos1011Row := ⟨[(58, (1 : Int)), (404, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row590 : Erdos1011Row := ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row592 : Erdos1011Row := ⟨[(45, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row594 : Erdos1011Row := ⟨[(58, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row598 : Erdos1011Row := ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row601 : Erdos1011Row := ⟨[(58, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row606 : Erdos1011Row := ⟨[(8, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row607 : Erdos1011Row := ⟨[(68, (1 : Int)), (421, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row609 : Erdos1011Row := ⟨[(16, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row611 : Erdos1011Row := ⟨[(68, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row614 : Erdos1011Row := ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row585,n41SharedS10A6L5StarR511J229T2Kind0Row587,n41SharedS10A6L5StarR511J229T2Kind0Row590,n41SharedS10A6L5StarR511J229T2Kind0Row592,n41SharedS10A6L5StarR511J229T2Kind0Row594,n41SharedS10A6L5StarR511J229T2Kind0Row598,n41SharedS10A6L5StarR511J229T2Kind0Row601,n41SharedS10A6L5StarR511J229T2Kind0Row606,n41SharedS10A6L5StarR511J229T2Kind0Row607,n41SharedS10A6L5StarR511J229T2Kind0Row609,n41SharedS10A6L5StarR511J229T2Kind0Row611,n41SharedS10A6L5StarR511J229T2Kind0Row614]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk13_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [585, 587, 590, 592, 594, 598, 601, 606, 607, 609, 611, 614] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk13, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row585_sub : n41SharedS10A6L5StarR511J229T2Kind0Row585 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row585_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row587_sub : n41SharedS10A6L5StarR511J229T2Kind0Row587 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row587_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row590_sub : n41SharedS10A6L5StarR511J229T2Kind0Row590 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row590_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row592_sub : n41SharedS10A6L5StarR511J229T2Kind0Row592 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row592_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row594_sub : n41SharedS10A6L5StarR511J229T2Kind0Row594 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row594_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row598_sub : n41SharedS10A6L5StarR511J229T2Kind0Row598 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row598_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row601_sub : n41SharedS10A6L5StarR511J229T2Kind0Row601 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row601_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row606_sub : n41SharedS10A6L5StarR511J229T2Kind0Row606 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row606_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row607_sub : n41SharedS10A6L5StarR511J229T2Kind0Row607 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row607_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row609_sub : n41SharedS10A6L5StarR511J229T2Kind0Row609 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row609_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row611_sub : n41SharedS10A6L5StarR511J229T2Kind0Row611 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row611_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row614_sub : n41SharedS10A6L5StarR511J229T2Kind0Row614 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row614_sub
end ProofLab.Erdos1011N41
