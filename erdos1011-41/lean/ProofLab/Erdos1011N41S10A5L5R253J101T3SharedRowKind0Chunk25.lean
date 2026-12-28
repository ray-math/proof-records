import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row772 : Erdos1011Row := ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row774 : Erdos1011Row := ⟨[(27, (1 : Int)), (488, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row779 : Erdos1011Row := ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row780 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row781 : Erdos1011Row := ⟨[(27, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row782 : Erdos1011Row := ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row789 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row790 : Erdos1011Row := ⟨[(7, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row791 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row792 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row815 : Erdos1011Row := ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row816 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row772,n41SharedS10A5L5R253J101T3Kind0Row774,n41SharedS10A5L5R253J101T3Kind0Row779,n41SharedS10A5L5R253J101T3Kind0Row780,n41SharedS10A5L5R253J101T3Kind0Row781,n41SharedS10A5L5R253J101T3Kind0Row782,n41SharedS10A5L5R253J101T3Kind0Row789,n41SharedS10A5L5R253J101T3Kind0Row790,n41SharedS10A5L5R253J101T3Kind0Row791,n41SharedS10A5L5R253J101T3Kind0Row792,n41SharedS10A5L5R253J101T3Kind0Row815,n41SharedS10A5L5R253J101T3Kind0Row816]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk25_eq : n41SharedS10A5L5R253J101T3Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [772, 774, 779, 780, 781, 782, 789, 790, 791, 792, 815, 816] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk25, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row772_sub : n41SharedS10A5L5R253J101T3Kind0Row772 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row772_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row774_sub : n41SharedS10A5L5R253J101T3Kind0Row774 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row774_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row779_sub : n41SharedS10A5L5R253J101T3Kind0Row779 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row779_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row780_sub : n41SharedS10A5L5R253J101T3Kind0Row780 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row780_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row781_sub : n41SharedS10A5L5R253J101T3Kind0Row781 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row781_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row782_sub : n41SharedS10A5L5R253J101T3Kind0Row782 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row782_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row789_sub : n41SharedS10A5L5R253J101T3Kind0Row789 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row789_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row790_sub : n41SharedS10A5L5R253J101T3Kind0Row790 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row790_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row791_sub : n41SharedS10A5L5R253J101T3Kind0Row791 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row791_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row792_sub : n41SharedS10A5L5R253J101T3Kind0Row792 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row792_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row815_sub : n41SharedS10A5L5R253J101T3Kind0Row815 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row815_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row816_sub : n41SharedS10A5L5R253J101T3Kind0Row816 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row816_sub
end ProofLab.Erdos1011N41
