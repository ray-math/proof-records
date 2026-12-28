import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row848 : Erdos1011Row := ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row851 : Erdos1011Row := ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row852 : Erdos1011Row := ⟨[(78, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row854 : Erdos1011Row := ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row857 : Erdos1011Row := ⟨[(8, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row858 : Erdos1011Row := ⟨[(35, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row859 : Erdos1011Row := ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row862 : Erdos1011Row := ⟨[(58, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row863 : Erdos1011Row := ⟨[(78, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row866 : Erdos1011Row := ⟨[(15, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row867 : Erdos1011Row := ⟨[(17, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row869 : Erdos1011Row := ⟨[(35, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk25 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row848,n41SharedS10A6L5StarR255J229T3Kind0Row851,n41SharedS10A6L5StarR255J229T3Kind0Row852,n41SharedS10A6L5StarR255J229T3Kind0Row854,n41SharedS10A6L5StarR255J229T3Kind0Row857,n41SharedS10A6L5StarR255J229T3Kind0Row858,n41SharedS10A6L5StarR255J229T3Kind0Row859,n41SharedS10A6L5StarR255J229T3Kind0Row862,n41SharedS10A6L5StarR255J229T3Kind0Row863,n41SharedS10A6L5StarR255J229T3Kind0Row866,n41SharedS10A6L5StarR255J229T3Kind0Row867,n41SharedS10A6L5StarR255J229T3Kind0Row869]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk25_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk25 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [848, 851, 852, 854, 857, 858, 859, 862, 863, 866, 867, 869] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk25, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk25_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row848_sub : n41SharedS10A6L5StarR255J229T3Kind0Row848 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row848_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row851_sub : n41SharedS10A6L5StarR255J229T3Kind0Row851 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row851_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row852_sub : n41SharedS10A6L5StarR255J229T3Kind0Row852 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row852_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row854_sub : n41SharedS10A6L5StarR255J229T3Kind0Row854 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row854_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row857_sub : n41SharedS10A6L5StarR255J229T3Kind0Row857 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row857_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row858_sub : n41SharedS10A6L5StarR255J229T3Kind0Row858 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row858_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row859_sub : n41SharedS10A6L5StarR255J229T3Kind0Row859 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row859_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row862_sub : n41SharedS10A6L5StarR255J229T3Kind0Row862 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row862_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row863_sub : n41SharedS10A6L5StarR255J229T3Kind0Row863 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row863_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row866_sub : n41SharedS10A6L5StarR255J229T3Kind0Row866 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row866_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row867_sub : n41SharedS10A6L5StarR255J229T3Kind0Row867 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row867_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row869_sub : n41SharedS10A6L5StarR255J229T3Kind0Row869 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk25_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row869_sub
end ProofLab.Erdos1011N41
