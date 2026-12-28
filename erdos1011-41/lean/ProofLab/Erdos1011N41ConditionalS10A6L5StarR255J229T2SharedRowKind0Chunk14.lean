import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row487 : Erdos1011Row := ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row488 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row493 : Erdos1011Row := ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row494 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row495 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row496 : Erdos1011Row := ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row497 : Erdos1011Row := ⟨[(45, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row498 : Erdos1011Row := ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row499 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row508 : Erdos1011Row := ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row509 : Erdos1011Row := ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row510 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row487,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row488,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row493,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row494,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row495,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row496,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row497,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row498,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row499,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row508,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row509,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row510]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [487, 488, 493, 494, 495, 496, 497, 498, 499, 508, 509, 510] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row487_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row487 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row487_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row488_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row488 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row488_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row493_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row493 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row493_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row494_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row494 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row494_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row495_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row495 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row495_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row496_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row496 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row496_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row497_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row497 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row497_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row498_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row498 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row498_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row499_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row499 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row499_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row508_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row508 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row508_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row509_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row509 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row509_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row510_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row510 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk14_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row510_sub
end ProofLab.Erdos1011N41
