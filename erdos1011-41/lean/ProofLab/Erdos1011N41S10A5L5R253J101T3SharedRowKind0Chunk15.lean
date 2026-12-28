import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row468 : Erdos1011Row := ⟨[(36, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row469 : Erdos1011Row := ⟨[(37, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row471 : Erdos1011Row := ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row472 : Erdos1011Row := ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row474 : Erdos1011Row := ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row477 : Erdos1011Row := ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row478 : Erdos1011Row := ⟨[(35, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row479 : Erdos1011Row := ⟨[(36, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row480 : Erdos1011Row := ⟨[(37, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row482 : Erdos1011Row := ⟨[(57, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row483 : Erdos1011Row := ⟨[(67, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row486 : Erdos1011Row := ⟨[(15, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk15 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row468,n41SharedS10A5L5R253J101T3Kind0Row469,n41SharedS10A5L5R253J101T3Kind0Row471,n41SharedS10A5L5R253J101T3Kind0Row472,n41SharedS10A5L5R253J101T3Kind0Row474,n41SharedS10A5L5R253J101T3Kind0Row477,n41SharedS10A5L5R253J101T3Kind0Row478,n41SharedS10A5L5R253J101T3Kind0Row479,n41SharedS10A5L5R253J101T3Kind0Row480,n41SharedS10A5L5R253J101T3Kind0Row482,n41SharedS10A5L5R253J101T3Kind0Row483,n41SharedS10A5L5R253J101T3Kind0Row486]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk15_eq : n41SharedS10A5L5R253J101T3Kind0Chunk15 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [468, 469, 471, 472, 474, 477, 478, 479, 480, 482, 483, 486] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk15_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk15, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row468_sub : n41SharedS10A5L5R253J101T3Kind0Row468 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row468_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row469_sub : n41SharedS10A5L5R253J101T3Kind0Row469 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row469_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row471_sub : n41SharedS10A5L5R253J101T3Kind0Row471 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row471_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row472_sub : n41SharedS10A5L5R253J101T3Kind0Row472 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row472_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row474_sub : n41SharedS10A5L5R253J101T3Kind0Row474 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row474_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row477_sub : n41SharedS10A5L5R253J101T3Kind0Row477 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row477_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row478_sub : n41SharedS10A5L5R253J101T3Kind0Row478 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row478_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row479_sub : n41SharedS10A5L5R253J101T3Kind0Row479 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row479_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row480_sub : n41SharedS10A5L5R253J101T3Kind0Row480 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row480_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row482_sub : n41SharedS10A5L5R253J101T3Kind0Row482 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row482_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row483_sub : n41SharedS10A5L5R253J101T3Kind0Row483 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row483_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row486_sub : n41SharedS10A5L5R253J101T3Kind0Row486 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk15_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row486_sub
end ProofLab.Erdos1011N41
