import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row861 : Erdos1011Row := ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row862 : Erdos1011Row := ⟨[(58, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row866 : Erdos1011Row := ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row869 : Erdos1011Row := ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row870 : Erdos1011Row := ⟨[(37, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row872 : Erdos1011Row := ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row873 : Erdos1011Row := ⟨[(58, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row876 : Erdos1011Row := ⟨[(45, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row877 : Erdos1011Row := ⟨[(47, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row878 : Erdos1011Row := ⟨[(48, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row879 : Erdos1011Row := ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row880 : Erdos1011Row := ⟨[(58, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk33 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row861,n41SharedS10A6L5StarR127J101T2Kind0Row862,n41SharedS10A6L5StarR127J101T2Kind0Row866,n41SharedS10A6L5StarR127J101T2Kind0Row869,n41SharedS10A6L5StarR127J101T2Kind0Row870,n41SharedS10A6L5StarR127J101T2Kind0Row872,n41SharedS10A6L5StarR127J101T2Kind0Row873,n41SharedS10A6L5StarR127J101T2Kind0Row876,n41SharedS10A6L5StarR127J101T2Kind0Row877,n41SharedS10A6L5StarR127J101T2Kind0Row878,n41SharedS10A6L5StarR127J101T2Kind0Row879,n41SharedS10A6L5StarR127J101T2Kind0Row880]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk33_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk33 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [861, 862, 866, 869, 870, 872, 873, 876, 877, 878, 879, 880] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk33, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk33_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row861_sub : n41SharedS10A6L5StarR127J101T2Kind0Row861 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row861_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row862_sub : n41SharedS10A6L5StarR127J101T2Kind0Row862 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row862_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row866_sub : n41SharedS10A6L5StarR127J101T2Kind0Row866 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row866_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row869_sub : n41SharedS10A6L5StarR127J101T2Kind0Row869 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row869_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row870_sub : n41SharedS10A6L5StarR127J101T2Kind0Row870 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row870_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row872_sub : n41SharedS10A6L5StarR127J101T2Kind0Row872 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row872_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row873_sub : n41SharedS10A6L5StarR127J101T2Kind0Row873 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row873_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row876_sub : n41SharedS10A6L5StarR127J101T2Kind0Row876 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row876_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row877_sub : n41SharedS10A6L5StarR127J101T2Kind0Row877 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row877_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row878_sub : n41SharedS10A6L5StarR127J101T2Kind0Row878 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row878_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row879_sub : n41SharedS10A6L5StarR127J101T2Kind0Row879 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row879_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row880_sub : n41SharedS10A6L5StarR127J101T2Kind0Row880 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk33_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row880_sub
end ProofLab.Erdos1011N41
