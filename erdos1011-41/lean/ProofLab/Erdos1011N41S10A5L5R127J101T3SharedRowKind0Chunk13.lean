import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row350 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row352 : Erdos1011Row := ⟨[(35, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row354 : Erdos1011Row := ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row356 : Erdos1011Row := ⟨[(45, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row357 : Erdos1011Row := ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row358 : Erdos1011Row := ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row360 : Erdos1011Row := ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row361 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row363 : Erdos1011Row := ⟨[(45, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row364 : Erdos1011Row := ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row365 : Erdos1011Row := ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row369 : Erdos1011Row := ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk13 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row350,n41SharedS10A5L5R127J101T3Kind0Row352,n41SharedS10A5L5R127J101T3Kind0Row354,n41SharedS10A5L5R127J101T3Kind0Row356,n41SharedS10A5L5R127J101T3Kind0Row357,n41SharedS10A5L5R127J101T3Kind0Row358,n41SharedS10A5L5R127J101T3Kind0Row360,n41SharedS10A5L5R127J101T3Kind0Row361,n41SharedS10A5L5R127J101T3Kind0Row363,n41SharedS10A5L5R127J101T3Kind0Row364,n41SharedS10A5L5R127J101T3Kind0Row365,n41SharedS10A5L5R127J101T3Kind0Row369]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk13_eq : n41SharedS10A5L5R127J101T3Kind0Chunk13 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [350, 352, 354, 356, 357, 358, 360, 361, 363, 364, 365, 369] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk13_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk13, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row350_sub : n41SharedS10A5L5R127J101T3Kind0Row350 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row350_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row352_sub : n41SharedS10A5L5R127J101T3Kind0Row352 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row352_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row354_sub : n41SharedS10A5L5R127J101T3Kind0Row354 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row354_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row356_sub : n41SharedS10A5L5R127J101T3Kind0Row356 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row356_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row357_sub : n41SharedS10A5L5R127J101T3Kind0Row357 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row357_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row358_sub : n41SharedS10A5L5R127J101T3Kind0Row358 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row358_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row360_sub : n41SharedS10A5L5R127J101T3Kind0Row360 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row360_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row361_sub : n41SharedS10A5L5R127J101T3Kind0Row361 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row361_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row363_sub : n41SharedS10A5L5R127J101T3Kind0Row363 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row363_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row364_sub : n41SharedS10A5L5R127J101T3Kind0Row364 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row364_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row365_sub : n41SharedS10A5L5R127J101T3Kind0Row365 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row365_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row369_sub : n41SharedS10A5L5R127J101T3Kind0Row369 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row369_sub
end ProofLab.Erdos1011N41
