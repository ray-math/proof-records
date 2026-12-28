import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row328 : Erdos1011Row := ⟨[(27, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row329 : Erdos1011Row := ⟨[(57, (1 : Int)), (264, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row333 : Erdos1011Row := ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row335 : Erdos1011Row := ⟨[(27, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row336 : Erdos1011Row := ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row338 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row339 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row340 : Erdos1011Row := ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row342 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row344 : Erdos1011Row := ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row345 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row347 : Erdos1011Row := ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk12 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row328,n41SharedS10A5L5R127J101T3Kind0Row329,n41SharedS10A5L5R127J101T3Kind0Row333,n41SharedS10A5L5R127J101T3Kind0Row335,n41SharedS10A5L5R127J101T3Kind0Row336,n41SharedS10A5L5R127J101T3Kind0Row338,n41SharedS10A5L5R127J101T3Kind0Row339,n41SharedS10A5L5R127J101T3Kind0Row340,n41SharedS10A5L5R127J101T3Kind0Row342,n41SharedS10A5L5R127J101T3Kind0Row344,n41SharedS10A5L5R127J101T3Kind0Row345,n41SharedS10A5L5R127J101T3Kind0Row347]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk12_eq : n41SharedS10A5L5R127J101T3Kind0Chunk12 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [328, 329, 333, 335, 336, 338, 339, 340, 342, 344, 345, 347] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk12_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk12, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row328_sub : n41SharedS10A5L5R127J101T3Kind0Row328 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row328_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row329_sub : n41SharedS10A5L5R127J101T3Kind0Row329 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row329_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row333_sub : n41SharedS10A5L5R127J101T3Kind0Row333 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row333_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row335_sub : n41SharedS10A5L5R127J101T3Kind0Row335 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row335_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row336_sub : n41SharedS10A5L5R127J101T3Kind0Row336 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row336_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row338_sub : n41SharedS10A5L5R127J101T3Kind0Row338 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row338_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row339_sub : n41SharedS10A5L5R127J101T3Kind0Row339 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row339_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row340_sub : n41SharedS10A5L5R127J101T3Kind0Row340 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row340_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row342_sub : n41SharedS10A5L5R127J101T3Kind0Row342 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row342_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row344_sub : n41SharedS10A5L5R127J101T3Kind0Row344 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row344_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row345_sub : n41SharedS10A5L5R127J101T3Kind0Row345 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row345_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row347_sub : n41SharedS10A5L5R127J101T3Kind0Row347 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row347_sub
end ProofLab.Erdos1011N41
