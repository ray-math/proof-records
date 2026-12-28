import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row801 : Erdos1011Row := ⟨[(48, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row802 : Erdos1011Row := ⟨[(78, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row806 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row807 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row809 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row812 : Erdos1011Row := ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row813 : Erdos1011Row := ⟨[(78, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row819 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row820 : Erdos1011Row := ⟨[(78, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row822 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row823 : Erdos1011Row := ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk22 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row801,n41SharedS10A6L5StarR509J229T3Kind0Row802,n41SharedS10A6L5StarR509J229T3Kind0Row806,n41SharedS10A6L5StarR509J229T3Kind0Row807,n41SharedS10A6L5StarR509J229T3Kind0Row809,n41SharedS10A6L5StarR509J229T3Kind0Row812,n41SharedS10A6L5StarR509J229T3Kind0Row813,n41SharedS10A6L5StarR509J229T3Kind0Row817,n41SharedS10A6L5StarR509J229T3Kind0Row819,n41SharedS10A6L5StarR509J229T3Kind0Row820,n41SharedS10A6L5StarR509J229T3Kind0Row822,n41SharedS10A6L5StarR509J229T3Kind0Row823]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk22_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [801, 802, 806, 807, 809, 812, 813, 817, 819, 820, 822, 823] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk22, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk22_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row801_sub : n41SharedS10A6L5StarR509J229T3Kind0Row801 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row801_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row802_sub : n41SharedS10A6L5StarR509J229T3Kind0Row802 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row802_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row806_sub : n41SharedS10A6L5StarR509J229T3Kind0Row806 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row806_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row807_sub : n41SharedS10A6L5StarR509J229T3Kind0Row807 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row807_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row809_sub : n41SharedS10A6L5StarR509J229T3Kind0Row809 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row809_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row812_sub : n41SharedS10A6L5StarR509J229T3Kind0Row812 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row812_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row813_sub : n41SharedS10A6L5StarR509J229T3Kind0Row813 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row813_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row817_sub : n41SharedS10A6L5StarR509J229T3Kind0Row817 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row817_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row819_sub : n41SharedS10A6L5StarR509J229T3Kind0Row819 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row819_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row820_sub : n41SharedS10A6L5StarR509J229T3Kind0Row820 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row820_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row822_sub : n41SharedS10A6L5StarR509J229T3Kind0Row822 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row822_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row823_sub : n41SharedS10A6L5StarR509J229T3Kind0Row823 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row823_sub
end ProofLab.Erdos1011N41
