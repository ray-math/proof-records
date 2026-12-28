import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row851 : Erdos1011Row := ⟨[(27, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row852 : Erdos1011Row := ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row853 : Erdos1011Row := ⟨[(57, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row854 : Erdos1011Row := ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row855 : Erdos1011Row := ⟨[(78, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row857 : Erdos1011Row := ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row858 : Erdos1011Row := ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row859 : Erdos1011Row := ⟨[(38, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row864 : Erdos1011Row := ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row866 : Erdos1011Row := ⟨[(7, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row867 : Erdos1011Row := ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row868 : Erdos1011Row := ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row851,n41SharedS10A5L5R127J101T2Kind0Row852,n41SharedS10A5L5R127J101T2Kind0Row853,n41SharedS10A5L5R127J101T2Kind0Row854,n41SharedS10A5L5R127J101T2Kind0Row855,n41SharedS10A5L5R127J101T2Kind0Row857,n41SharedS10A5L5R127J101T2Kind0Row858,n41SharedS10A5L5R127J101T2Kind0Row859,n41SharedS10A5L5R127J101T2Kind0Row864,n41SharedS10A5L5R127J101T2Kind0Row866,n41SharedS10A5L5R127J101T2Kind0Row867,n41SharedS10A5L5R127J101T2Kind0Row868]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk27_eq : n41SharedS10A5L5R127J101T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [851, 852, 853, 854, 855, 857, 858, 859, 864, 866, 867, 868] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk27, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row851_sub : n41SharedS10A5L5R127J101T2Kind0Row851 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row851_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row852_sub : n41SharedS10A5L5R127J101T2Kind0Row852 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row852_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row853_sub : n41SharedS10A5L5R127J101T2Kind0Row853 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row853_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row854_sub : n41SharedS10A5L5R127J101T2Kind0Row854 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row854_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row855_sub : n41SharedS10A5L5R127J101T2Kind0Row855 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row855_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row857_sub : n41SharedS10A5L5R127J101T2Kind0Row857 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row857_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row858_sub : n41SharedS10A5L5R127J101T2Kind0Row858 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row858_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row859_sub : n41SharedS10A5L5R127J101T2Kind0Row859 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row859_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row864_sub : n41SharedS10A5L5R127J101T2Kind0Row864 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row864_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row866_sub : n41SharedS10A5L5R127J101T2Kind0Row866 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row866_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row867_sub : n41SharedS10A5L5R127J101T2Kind0Row867 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row867_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row868_sub : n41SharedS10A5L5R127J101T2Kind0Row868 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row868_sub
end ProofLab.Erdos1011N41
