import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row823 : Erdos1011Row := ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row826 : Erdos1011Row := ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row831 : Erdos1011Row := ⟨[(28, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row833 : Erdos1011Row := ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row839 : Erdos1011Row := ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row842 : Erdos1011Row := ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row844 : Erdos1011Row := ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row845 : Erdos1011Row := ⟨[(78, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row847 : Erdos1011Row := ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row848 : Erdos1011Row := ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row851 : Erdos1011Row := ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row852 : Erdos1011Row := ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk21 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row823,n41SharedS10A6L5StarR511J229T2Kind0Row826,n41SharedS10A6L5StarR511J229T2Kind0Row831,n41SharedS10A6L5StarR511J229T2Kind0Row833,n41SharedS10A6L5StarR511J229T2Kind0Row839,n41SharedS10A6L5StarR511J229T2Kind0Row842,n41SharedS10A6L5StarR511J229T2Kind0Row844,n41SharedS10A6L5StarR511J229T2Kind0Row845,n41SharedS10A6L5StarR511J229T2Kind0Row847,n41SharedS10A6L5StarR511J229T2Kind0Row848,n41SharedS10A6L5StarR511J229T2Kind0Row851,n41SharedS10A6L5StarR511J229T2Kind0Row852]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk21_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk21 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [823, 826, 831, 833, 839, 842, 844, 845, 847, 848, 851, 852] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk21, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk21_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row823_sub : n41SharedS10A6L5StarR511J229T2Kind0Row823 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row823_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row826_sub : n41SharedS10A6L5StarR511J229T2Kind0Row826 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row826_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row831_sub : n41SharedS10A6L5StarR511J229T2Kind0Row831 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row831_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row833_sub : n41SharedS10A6L5StarR511J229T2Kind0Row833 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row833_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row839_sub : n41SharedS10A6L5StarR511J229T2Kind0Row839 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row839_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row842_sub : n41SharedS10A6L5StarR511J229T2Kind0Row842 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row842_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row844_sub : n41SharedS10A6L5StarR511J229T2Kind0Row844 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row844_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row845_sub : n41SharedS10A6L5StarR511J229T2Kind0Row845 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row845_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row847_sub : n41SharedS10A6L5StarR511J229T2Kind0Row847 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row847_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row848_sub : n41SharedS10A6L5StarR511J229T2Kind0Row848 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row848_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row851_sub : n41SharedS10A6L5StarR511J229T2Kind0Row851 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row851_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row852_sub : n41SharedS10A6L5StarR511J229T2Kind0Row852 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk21_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row852_sub
end ProofLab.Erdos1011N41
