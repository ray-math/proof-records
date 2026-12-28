import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row340 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row342 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row346 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row348 : Erdos1011Row := ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row350 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row351 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row353 : Erdos1011Row := ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row359 : Erdos1011Row := ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row360 : Erdos1011Row := ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row362 : Erdos1011Row := ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row367 : Erdos1011Row := ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row370 : Erdos1011Row := ⟨[(16, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row340,n41SharedS10A6L5StarR127J101T4Kind0Row342,n41SharedS10A6L5StarR127J101T4Kind0Row346,n41SharedS10A6L5StarR127J101T4Kind0Row348,n41SharedS10A6L5StarR127J101T4Kind0Row350,n41SharedS10A6L5StarR127J101T4Kind0Row351,n41SharedS10A6L5StarR127J101T4Kind0Row353,n41SharedS10A6L5StarR127J101T4Kind0Row359,n41SharedS10A6L5StarR127J101T4Kind0Row360,n41SharedS10A6L5StarR127J101T4Kind0Row362,n41SharedS10A6L5StarR127J101T4Kind0Row367,n41SharedS10A6L5StarR127J101T4Kind0Row370]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk9_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk9 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [340, 342, 346, 348, 350, 351, 353, 359, 360, 362, 367, 370] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk9_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row340_sub : n41SharedS10A6L5StarR127J101T4Kind0Row340 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row340_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row342_sub : n41SharedS10A6L5StarR127J101T4Kind0Row342 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row342_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row346_sub : n41SharedS10A6L5StarR127J101T4Kind0Row346 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row346_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row348_sub : n41SharedS10A6L5StarR127J101T4Kind0Row348 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row348_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row350_sub : n41SharedS10A6L5StarR127J101T4Kind0Row350 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row350_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row351_sub : n41SharedS10A6L5StarR127J101T4Kind0Row351 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row351_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row353_sub : n41SharedS10A6L5StarR127J101T4Kind0Row353 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row353_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row359_sub : n41SharedS10A6L5StarR127J101T4Kind0Row359 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row359_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row360_sub : n41SharedS10A6L5StarR127J101T4Kind0Row360 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row360_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row362_sub : n41SharedS10A6L5StarR127J101T4Kind0Row362 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row362_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row367_sub : n41SharedS10A6L5StarR127J101T4Kind0Row367 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row367_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row370_sub : n41SharedS10A6L5StarR127J101T4Kind0Row370 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row370_sub
end ProofLab.Erdos1011N41
