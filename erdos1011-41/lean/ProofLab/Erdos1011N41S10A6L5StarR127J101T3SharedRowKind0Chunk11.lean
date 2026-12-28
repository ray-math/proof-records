import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row328 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row329 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row330 : Erdos1011Row := ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row332 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row334 : Erdos1011Row := ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row335 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row337 : Erdos1011Row := ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row340 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row342 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row344 : Erdos1011Row := ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row346 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row347 : Erdos1011Row := ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk11 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row328,n41SharedS10A6L5StarR127J101T3Kind0Row329,n41SharedS10A6L5StarR127J101T3Kind0Row330,n41SharedS10A6L5StarR127J101T3Kind0Row332,n41SharedS10A6L5StarR127J101T3Kind0Row334,n41SharedS10A6L5StarR127J101T3Kind0Row335,n41SharedS10A6L5StarR127J101T3Kind0Row337,n41SharedS10A6L5StarR127J101T3Kind0Row340,n41SharedS10A6L5StarR127J101T3Kind0Row342,n41SharedS10A6L5StarR127J101T3Kind0Row344,n41SharedS10A6L5StarR127J101T3Kind0Row346,n41SharedS10A6L5StarR127J101T3Kind0Row347]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk11_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk11 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [328, 329, 330, 332, 334, 335, 337, 340, 342, 344, 346, 347] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk11, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk11_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row328_sub : n41SharedS10A6L5StarR127J101T3Kind0Row328 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row328_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row329_sub : n41SharedS10A6L5StarR127J101T3Kind0Row329 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row329_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row330_sub : n41SharedS10A6L5StarR127J101T3Kind0Row330 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row330_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row332_sub : n41SharedS10A6L5StarR127J101T3Kind0Row332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row332_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row334_sub : n41SharedS10A6L5StarR127J101T3Kind0Row334 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row334_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row335_sub : n41SharedS10A6L5StarR127J101T3Kind0Row335 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row335_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row337_sub : n41SharedS10A6L5StarR127J101T3Kind0Row337 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row337_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row340_sub : n41SharedS10A6L5StarR127J101T3Kind0Row340 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row340_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row342_sub : n41SharedS10A6L5StarR127J101T3Kind0Row342 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row342_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row344_sub : n41SharedS10A6L5StarR127J101T3Kind0Row344 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row344_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row346_sub : n41SharedS10A6L5StarR127J101T3Kind0Row346 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row346_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row347_sub : n41SharedS10A6L5StarR127J101T3Kind0Row347 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row347_sub
end ProofLab.Erdos1011N41
