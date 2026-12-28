import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row486 : Erdos1011Row := ⟨[(45, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row487 : Erdos1011Row := ⟨[(46, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row488 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row494 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row495 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row496 : Erdos1011Row := ⟨[(17, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row498 : Erdos1011Row := ⟨[(46, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row499 : Erdos1011Row := ⟨[(47, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row508 : Erdos1011Row := ⟨[(45, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row509 : Erdos1011Row := ⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row510 : Erdos1011Row := ⟨[(47, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row518 : Erdos1011Row := ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row486,n41SharedS10A6L5StarR509J229T3Kind0Row487,n41SharedS10A6L5StarR509J229T3Kind0Row488,n41SharedS10A6L5StarR509J229T3Kind0Row494,n41SharedS10A6L5StarR509J229T3Kind0Row495,n41SharedS10A6L5StarR509J229T3Kind0Row496,n41SharedS10A6L5StarR509J229T3Kind0Row498,n41SharedS10A6L5StarR509J229T3Kind0Row499,n41SharedS10A6L5StarR509J229T3Kind0Row508,n41SharedS10A6L5StarR509J229T3Kind0Row509,n41SharedS10A6L5StarR509J229T3Kind0Row510,n41SharedS10A6L5StarR509J229T3Kind0Row518]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk11_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [486, 487, 488, 494, 495, 496, 498, 499, 508, 509, 510, 518] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row486_sub : n41SharedS10A6L5StarR509J229T3Kind0Row486 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row486_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row487_sub : n41SharedS10A6L5StarR509J229T3Kind0Row487 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row487_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row488_sub : n41SharedS10A6L5StarR509J229T3Kind0Row488 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row488_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row494_sub : n41SharedS10A6L5StarR509J229T3Kind0Row494 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row494_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row495_sub : n41SharedS10A6L5StarR509J229T3Kind0Row495 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row495_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row496_sub : n41SharedS10A6L5StarR509J229T3Kind0Row496 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row496_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row498_sub : n41SharedS10A6L5StarR509J229T3Kind0Row498 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row498_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row499_sub : n41SharedS10A6L5StarR509J229T3Kind0Row499 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row499_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row508_sub : n41SharedS10A6L5StarR509J229T3Kind0Row508 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row508_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row509_sub : n41SharedS10A6L5StarR509J229T3Kind0Row509 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row509_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row510_sub : n41SharedS10A6L5StarR509J229T3Kind0Row510 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row510_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row518_sub : n41SharedS10A6L5StarR509J229T3Kind0Row518 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row518_sub
end ProofLab.Erdos1011N41
