import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row336 : Erdos1011Row := ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row342 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row344 : Erdos1011Row := ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row347 : Erdos1011Row := ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row354 : Erdos1011Row := ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row357 : Erdos1011Row := ⟨[(47, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row358 : Erdos1011Row := ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row361 : Erdos1011Row := ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row364 : Erdos1011Row := ⟨[(47, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row365 : Erdos1011Row := ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row369 : Erdos1011Row := ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row371 : Erdos1011Row := ⟨[(47, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row336,n41SharedS10A5L5R253J101T4Kind0Row342,n41SharedS10A5L5R253J101T4Kind0Row344,n41SharedS10A5L5R253J101T4Kind0Row347,n41SharedS10A5L5R253J101T4Kind0Row354,n41SharedS10A5L5R253J101T4Kind0Row357,n41SharedS10A5L5R253J101T4Kind0Row358,n41SharedS10A5L5R253J101T4Kind0Row361,n41SharedS10A5L5R253J101T4Kind0Row364,n41SharedS10A5L5R253J101T4Kind0Row365,n41SharedS10A5L5R253J101T4Kind0Row369,n41SharedS10A5L5R253J101T4Kind0Row371]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk7_eq : n41SharedS10A5L5R253J101T4Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [336, 342, 344, 347, 354, 357, 358, 361, 364, 365, 369, 371] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk7, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row336_sub : n41SharedS10A5L5R253J101T4Kind0Row336 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row336_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row342_sub : n41SharedS10A5L5R253J101T4Kind0Row342 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row342_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row344_sub : n41SharedS10A5L5R253J101T4Kind0Row344 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row344_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row347_sub : n41SharedS10A5L5R253J101T4Kind0Row347 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row347_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row354_sub : n41SharedS10A5L5R253J101T4Kind0Row354 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row354_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row357_sub : n41SharedS10A5L5R253J101T4Kind0Row357 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row357_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row358_sub : n41SharedS10A5L5R253J101T4Kind0Row358 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row358_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row361_sub : n41SharedS10A5L5R253J101T4Kind0Row361 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row361_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row364_sub : n41SharedS10A5L5R253J101T4Kind0Row364 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row364_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row365_sub : n41SharedS10A5L5R253J101T4Kind0Row365 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row365_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row369_sub : n41SharedS10A5L5R253J101T4Kind0Row369 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row369_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row371_sub : n41SharedS10A5L5R253J101T4Kind0Row371 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row371_sub
end ProofLab.Erdos1011N41
