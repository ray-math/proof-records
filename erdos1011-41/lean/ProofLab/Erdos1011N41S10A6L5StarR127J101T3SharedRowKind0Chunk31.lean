import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row805 : Erdos1011Row := ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row806 : Erdos1011Row := ⟨[(28, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row807 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row808 : Erdos1011Row := ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row816 : Erdos1011Row := ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row817 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row818 : Erdos1011Row := ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row819 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row822 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row825 : Erdos1011Row := ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row826 : Erdos1011Row := ⟨[(58, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row830 : Erdos1011Row := ⟨[(27, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk31 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row805,n41SharedS10A6L5StarR127J101T3Kind0Row806,n41SharedS10A6L5StarR127J101T3Kind0Row807,n41SharedS10A6L5StarR127J101T3Kind0Row808,n41SharedS10A6L5StarR127J101T3Kind0Row816,n41SharedS10A6L5StarR127J101T3Kind0Row817,n41SharedS10A6L5StarR127J101T3Kind0Row818,n41SharedS10A6L5StarR127J101T3Kind0Row819,n41SharedS10A6L5StarR127J101T3Kind0Row822,n41SharedS10A6L5StarR127J101T3Kind0Row825,n41SharedS10A6L5StarR127J101T3Kind0Row826,n41SharedS10A6L5StarR127J101T3Kind0Row830]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk31_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk31 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [805, 806, 807, 808, 816, 817, 818, 819, 822, 825, 826, 830] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk31, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk31_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row805_sub : n41SharedS10A6L5StarR127J101T3Kind0Row805 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row805_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row806_sub : n41SharedS10A6L5StarR127J101T3Kind0Row806 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row806_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row807_sub : n41SharedS10A6L5StarR127J101T3Kind0Row807 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row807_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row808_sub : n41SharedS10A6L5StarR127J101T3Kind0Row808 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row808_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row816_sub : n41SharedS10A6L5StarR127J101T3Kind0Row816 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row816_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row817_sub : n41SharedS10A6L5StarR127J101T3Kind0Row817 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row817_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row818_sub : n41SharedS10A6L5StarR127J101T3Kind0Row818 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row818_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row819_sub : n41SharedS10A6L5StarR127J101T3Kind0Row819 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row819_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row822_sub : n41SharedS10A6L5StarR127J101T3Kind0Row822 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row822_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row825_sub : n41SharedS10A6L5StarR127J101T3Kind0Row825 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row825_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row826_sub : n41SharedS10A6L5StarR127J101T3Kind0Row826 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row826_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row830_sub : n41SharedS10A6L5StarR127J101T3Kind0Row830 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk31_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row830_sub
end ProofLab.Erdos1011N41
