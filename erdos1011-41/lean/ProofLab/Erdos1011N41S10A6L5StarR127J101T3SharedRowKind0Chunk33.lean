import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row854 : Erdos1011Row := ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row856 : Erdos1011Row := ⟨[(7, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row857 : Erdos1011Row := ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row858 : Erdos1011Row := ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row861 : Erdos1011Row := ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row866 : Erdos1011Row := ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row869 : Erdos1011Row := ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row872 : Erdos1011Row := ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row873 : Erdos1011Row := ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row876 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row877 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row878 : Erdos1011Row := ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row854,n41SharedS10A6L5StarR127J101T3Kind0Row856,n41SharedS10A6L5StarR127J101T3Kind0Row857,n41SharedS10A6L5StarR127J101T3Kind0Row858,n41SharedS10A6L5StarR127J101T3Kind0Row861,n41SharedS10A6L5StarR127J101T3Kind0Row866,n41SharedS10A6L5StarR127J101T3Kind0Row869,n41SharedS10A6L5StarR127J101T3Kind0Row872,n41SharedS10A6L5StarR127J101T3Kind0Row873,n41SharedS10A6L5StarR127J101T3Kind0Row876,n41SharedS10A6L5StarR127J101T3Kind0Row877,n41SharedS10A6L5StarR127J101T3Kind0Row878]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk33_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [854, 856, 857, 858, 861, 866, 869, 872, 873, 876, 877, 878] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk33, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row854_sub : n41SharedS10A6L5StarR127J101T3Kind0Row854 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row854_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row856_sub : n41SharedS10A6L5StarR127J101T3Kind0Row856 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row856_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row857_sub : n41SharedS10A6L5StarR127J101T3Kind0Row857 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row857_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row858_sub : n41SharedS10A6L5StarR127J101T3Kind0Row858 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row858_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row861_sub : n41SharedS10A6L5StarR127J101T3Kind0Row861 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row861_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row866_sub : n41SharedS10A6L5StarR127J101T3Kind0Row866 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row866_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row869_sub : n41SharedS10A6L5StarR127J101T3Kind0Row869 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row869_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row872_sub : n41SharedS10A6L5StarR127J101T3Kind0Row872 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row872_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row873_sub : n41SharedS10A6L5StarR127J101T3Kind0Row873 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row873_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row876_sub : n41SharedS10A6L5StarR127J101T3Kind0Row876 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row876_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row877_sub : n41SharedS10A6L5StarR127J101T3Kind0Row877 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row877_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row878_sub : n41SharedS10A6L5StarR127J101T3Kind0Row878 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row878_sub
end ProofLab.Erdos1011N41
