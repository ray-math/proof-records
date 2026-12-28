import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row772 : Erdos1011Row := ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row779 : Erdos1011Row := ⟨[(7, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row780 : Erdos1011Row := ⟨[(8, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row781 : Erdos1011Row := ⟨[(27, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row782 : Erdos1011Row := ⟨[(28, (1 : Int)), (489, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row785 : Erdos1011Row := ⟨[(37, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row786 : Erdos1011Row := ⟨[(38, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row787 : Erdos1011Row := ⟨[(78, (1 : Int)), (492, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row789 : Erdos1011Row := ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row790 : Erdos1011Row := ⟨[(7, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row791 : Erdos1011Row := ⟨[(8, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row792 : Erdos1011Row := ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk30 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row772,n41SharedS10A5L5R127J101T4Kind0Row779,n41SharedS10A5L5R127J101T4Kind0Row780,n41SharedS10A5L5R127J101T4Kind0Row781,n41SharedS10A5L5R127J101T4Kind0Row782,n41SharedS10A5L5R127J101T4Kind0Row785,n41SharedS10A5L5R127J101T4Kind0Row786,n41SharedS10A5L5R127J101T4Kind0Row787,n41SharedS10A5L5R127J101T4Kind0Row789,n41SharedS10A5L5R127J101T4Kind0Row790,n41SharedS10A5L5R127J101T4Kind0Row791,n41SharedS10A5L5R127J101T4Kind0Row792]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk30_eq : n41SharedS10A5L5R127J101T4Kind0Chunk30 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [772, 779, 780, 781, 782, 785, 786, 787, 789, 790, 791, 792] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk30_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk30, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk30_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row772_sub : n41SharedS10A5L5R127J101T4Kind0Row772 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row772_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row779_sub : n41SharedS10A5L5R127J101T4Kind0Row779 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row779_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row780_sub : n41SharedS10A5L5R127J101T4Kind0Row780 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row780_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row781_sub : n41SharedS10A5L5R127J101T4Kind0Row781 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row781_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row782_sub : n41SharedS10A5L5R127J101T4Kind0Row782 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row782_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row785_sub : n41SharedS10A5L5R127J101T4Kind0Row785 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row785_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row786_sub : n41SharedS10A5L5R127J101T4Kind0Row786 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row786_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row787_sub : n41SharedS10A5L5R127J101T4Kind0Row787 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row787_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row789_sub : n41SharedS10A5L5R127J101T4Kind0Row789 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row789_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row790_sub : n41SharedS10A5L5R127J101T4Kind0Row790 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row790_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row791_sub : n41SharedS10A5L5R127J101T4Kind0Row791 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row791_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row792_sub : n41SharedS10A5L5R127J101T4Kind0Row792 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk30_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row792_sub
end ProofLab.Erdos1011N41
