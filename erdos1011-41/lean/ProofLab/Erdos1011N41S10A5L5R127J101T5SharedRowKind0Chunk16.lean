import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T5Kind0Row804 : Erdos1011Row := ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row805 : Erdos1011Row := ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row806 : Erdos1011Row := ⟨[(502, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row807 : Erdos1011Row := ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row817 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row818 : Erdos1011Row := ⟨[(48, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row826 : Erdos1011Row := ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row827 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row828 : Erdos1011Row := ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row829 : Erdos1011Row := ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row832 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T5Kind0Row840 : Erdos1011Row := ⟨[(27, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T5Kind0Chunk16 : List Erdos1011Row := [n41SharedS10A5L5R127J101T5Kind0Row804,n41SharedS10A5L5R127J101T5Kind0Row805,n41SharedS10A5L5R127J101T5Kind0Row806,n41SharedS10A5L5R127J101T5Kind0Row807,n41SharedS10A5L5R127J101T5Kind0Row817,n41SharedS10A5L5R127J101T5Kind0Row818,n41SharedS10A5L5R127J101T5Kind0Row826,n41SharedS10A5L5R127J101T5Kind0Row827,n41SharedS10A5L5R127J101T5Kind0Row828,n41SharedS10A5L5R127J101T5Kind0Row829,n41SharedS10A5L5R127J101T5Kind0Row832,n41SharedS10A5L5R127J101T5Kind0Row840]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T5Kind0Chunk16_eq : n41SharedS10A5L5R127J101T5Kind0Chunk16 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 5) [804, 805, 806, 807, 817, 818, 826, 827, 828, 829, 832, 840] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T5Kind0Chunk16_sub : ∀ r ∈ n41SharedS10A5L5R127J101T5Kind0Chunk16, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T5Kind0Chunk16_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T5Kind0Row804_sub : n41SharedS10A5L5R127J101T5Kind0Row804 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T5Kind0Row804_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row805_sub : n41SharedS10A5L5R127J101T5Kind0Row805 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T5Kind0Row805_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row806_sub : n41SharedS10A5L5R127J101T5Kind0Row806 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row806_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row807_sub : n41SharedS10A5L5R127J101T5Kind0Row807 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row807_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row817_sub : n41SharedS10A5L5R127J101T5Kind0Row817 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row817_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row818_sub : n41SharedS10A5L5R127J101T5Kind0Row818 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row818_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row826_sub : n41SharedS10A5L5R127J101T5Kind0Row826 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row826_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row827_sub : n41SharedS10A5L5R127J101T5Kind0Row827 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row827_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row828_sub : n41SharedS10A5L5R127J101T5Kind0Row828 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row828_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row829_sub : n41SharedS10A5L5R127J101T5Kind0Row829 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row829_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row832_sub : n41SharedS10A5L5R127J101T5Kind0Row832 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row832_sub
theorem n41SharedS10A5L5R127J101T5Kind0Row840_sub : n41SharedS10A5L5R127J101T5Kind0Row840 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 := by
  apply n41SharedS10A5L5R127J101T5Kind0Chunk16_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T5Kind0Row840_sub
end ProofLab.Erdos1011N41
