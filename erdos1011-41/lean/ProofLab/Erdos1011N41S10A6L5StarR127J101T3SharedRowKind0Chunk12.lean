import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row348 : Erdos1011Row := ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row350 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row351 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row353 : Erdos1011Row := ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row354 : Erdos1011Row := ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row355 : Erdos1011Row := ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row359 : Erdos1011Row := ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row360 : Erdos1011Row := ⟨[(45, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row361 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row362 : Erdos1011Row := ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row367 : Erdos1011Row := ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row368 : Erdos1011Row := ⟨[(67, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk12 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row348,n41SharedS10A6L5StarR127J101T3Kind0Row350,n41SharedS10A6L5StarR127J101T3Kind0Row351,n41SharedS10A6L5StarR127J101T3Kind0Row353,n41SharedS10A6L5StarR127J101T3Kind0Row354,n41SharedS10A6L5StarR127J101T3Kind0Row355,n41SharedS10A6L5StarR127J101T3Kind0Row359,n41SharedS10A6L5StarR127J101T3Kind0Row360,n41SharedS10A6L5StarR127J101T3Kind0Row361,n41SharedS10A6L5StarR127J101T3Kind0Row362,n41SharedS10A6L5StarR127J101T3Kind0Row367,n41SharedS10A6L5StarR127J101T3Kind0Row368]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk12_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [348, 350, 351, 353, 354, 355, 359, 360, 361, 362, 367, 368] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk12, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row348_sub : n41SharedS10A6L5StarR127J101T3Kind0Row348 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row348_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row350_sub : n41SharedS10A6L5StarR127J101T3Kind0Row350 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row350_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row351_sub : n41SharedS10A6L5StarR127J101T3Kind0Row351 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row351_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row353_sub : n41SharedS10A6L5StarR127J101T3Kind0Row353 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row353_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row354_sub : n41SharedS10A6L5StarR127J101T3Kind0Row354 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row354_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row355_sub : n41SharedS10A6L5StarR127J101T3Kind0Row355 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row355_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row359_sub : n41SharedS10A6L5StarR127J101T3Kind0Row359 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row359_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row360_sub : n41SharedS10A6L5StarR127J101T3Kind0Row360 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row360_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row361_sub : n41SharedS10A6L5StarR127J101T3Kind0Row361 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row361_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row362_sub : n41SharedS10A6L5StarR127J101T3Kind0Row362 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row362_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row367_sub : n41SharedS10A6L5StarR127J101T3Kind0Row367 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row367_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row368_sub : n41SharedS10A6L5StarR127J101T3Kind0Row368 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row368_sub
end ProofLab.Erdos1011N41
