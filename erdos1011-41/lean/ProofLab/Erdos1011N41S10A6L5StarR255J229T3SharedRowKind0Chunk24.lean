import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row809 : Erdos1011Row := ⟨[(78, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row820 : Erdos1011Row := ⟨[(78, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row822 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row823 : Erdos1011Row := ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row826 : Erdos1011Row := ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row827 : Erdos1011Row := ⟨[(78, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row839 : Erdos1011Row := ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row842 : Erdos1011Row := ⟨[(28, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row844 : Erdos1011Row := ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row845 : Erdos1011Row := ⟨[(78, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row847 : Erdos1011Row := ⟨[(35, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk24 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row809,n41SharedS10A6L5StarR255J229T3Kind0Row817,n41SharedS10A6L5StarR255J229T3Kind0Row820,n41SharedS10A6L5StarR255J229T3Kind0Row822,n41SharedS10A6L5StarR255J229T3Kind0Row823,n41SharedS10A6L5StarR255J229T3Kind0Row826,n41SharedS10A6L5StarR255J229T3Kind0Row827,n41SharedS10A6L5StarR255J229T3Kind0Row839,n41SharedS10A6L5StarR255J229T3Kind0Row842,n41SharedS10A6L5StarR255J229T3Kind0Row844,n41SharedS10A6L5StarR255J229T3Kind0Row845,n41SharedS10A6L5StarR255J229T3Kind0Row847]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk24_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk24 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [809, 817, 820, 822, 823, 826, 827, 839, 842, 844, 845, 847] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk24, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk24_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row809_sub : n41SharedS10A6L5StarR255J229T3Kind0Row809 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row809_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row817_sub : n41SharedS10A6L5StarR255J229T3Kind0Row817 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row817_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row820_sub : n41SharedS10A6L5StarR255J229T3Kind0Row820 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row820_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row822_sub : n41SharedS10A6L5StarR255J229T3Kind0Row822 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row822_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row823_sub : n41SharedS10A6L5StarR255J229T3Kind0Row823 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row823_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row826_sub : n41SharedS10A6L5StarR255J229T3Kind0Row826 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row826_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row827_sub : n41SharedS10A6L5StarR255J229T3Kind0Row827 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row827_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row839_sub : n41SharedS10A6L5StarR255J229T3Kind0Row839 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row839_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row842_sub : n41SharedS10A6L5StarR255J229T3Kind0Row842 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row842_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row844_sub : n41SharedS10A6L5StarR255J229T3Kind0Row844 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row844_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row845_sub : n41SharedS10A6L5StarR255J229T3Kind0Row845 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row845_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row847_sub : n41SharedS10A6L5StarR255J229T3Kind0Row847 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk24_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row847_sub
end ProofLab.Erdos1011N41
