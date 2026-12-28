import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row478 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row482 : Erdos1011Row := ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row483 : Erdos1011Row := ⟨[(67, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row486 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row487 : Erdos1011Row := ⟨[(16, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row493 : Erdos1011Row := ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row494 : Erdos1011Row := ⟨[(67, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row498 : Erdos1011Row := ⟨[(47, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row500 : Erdos1011Row := ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row501 : Erdos1011Row := ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row504 : Erdos1011Row := ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row505 : Erdos1011Row := ⟨[(16, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk11 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row478,n41SharedS10A5L5R253J101T4Kind0Row482,n41SharedS10A5L5R253J101T4Kind0Row483,n41SharedS10A5L5R253J101T4Kind0Row486,n41SharedS10A5L5R253J101T4Kind0Row487,n41SharedS10A5L5R253J101T4Kind0Row493,n41SharedS10A5L5R253J101T4Kind0Row494,n41SharedS10A5L5R253J101T4Kind0Row498,n41SharedS10A5L5R253J101T4Kind0Row500,n41SharedS10A5L5R253J101T4Kind0Row501,n41SharedS10A5L5R253J101T4Kind0Row504,n41SharedS10A5L5R253J101T4Kind0Row505]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk11_eq : n41SharedS10A5L5R253J101T4Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [478, 482, 483, 486, 487, 493, 494, 498, 500, 501, 504, 505] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk11_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk11, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row478_sub : n41SharedS10A5L5R253J101T4Kind0Row478 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row478_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row482_sub : n41SharedS10A5L5R253J101T4Kind0Row482 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row482_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row483_sub : n41SharedS10A5L5R253J101T4Kind0Row483 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row483_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row486_sub : n41SharedS10A5L5R253J101T4Kind0Row486 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row486_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row487_sub : n41SharedS10A5L5R253J101T4Kind0Row487 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row487_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row493_sub : n41SharedS10A5L5R253J101T4Kind0Row493 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row493_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row494_sub : n41SharedS10A5L5R253J101T4Kind0Row494 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row494_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row498_sub : n41SharedS10A5L5R253J101T4Kind0Row498 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row498_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row500_sub : n41SharedS10A5L5R253J101T4Kind0Row500 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row500_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row501_sub : n41SharedS10A5L5R253J101T4Kind0Row501 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row501_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row504_sub : n41SharedS10A5L5R253J101T4Kind0Row504 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row504_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row505_sub : n41SharedS10A5L5R253J101T4Kind0Row505 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row505_sub
end ProofLab.Erdos1011N41
