import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row1754 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1759 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1760 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1761 : Erdos1011Row := ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1762 : Erdos1011Row := ⟨[(48, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1763 : Erdos1011Row := ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1764 : Erdos1011Row := ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1765 : Erdos1011Row := ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1768 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1773 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1774 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row1775 : Erdos1011Row := ⟨[(68, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk78 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row1754,n41SharedS10A5L5R127J101T3Kind0Row1759,n41SharedS10A5L5R127J101T3Kind0Row1760,n41SharedS10A5L5R127J101T3Kind0Row1761,n41SharedS10A5L5R127J101T3Kind0Row1762,n41SharedS10A5L5R127J101T3Kind0Row1763,n41SharedS10A5L5R127J101T3Kind0Row1764,n41SharedS10A5L5R127J101T3Kind0Row1765,n41SharedS10A5L5R127J101T3Kind0Row1768,n41SharedS10A5L5R127J101T3Kind0Row1773,n41SharedS10A5L5R127J101T3Kind0Row1774,n41SharedS10A5L5R127J101T3Kind0Row1775]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk78_eq : n41SharedS10A5L5R127J101T3Kind0Chunk78 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [1754, 1759, 1760, 1761, 1762, 1763, 1764, 1765, 1768, 1773, 1774, 1775] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk78_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk78, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk78_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row1754_sub : n41SharedS10A5L5R127J101T3Kind0Row1754 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1754_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1759_sub : n41SharedS10A5L5R127J101T3Kind0Row1759 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1759_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1760_sub : n41SharedS10A5L5R127J101T3Kind0Row1760 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1760_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1761_sub : n41SharedS10A5L5R127J101T3Kind0Row1761 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1761_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1762_sub : n41SharedS10A5L5R127J101T3Kind0Row1762 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1762_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1763_sub : n41SharedS10A5L5R127J101T3Kind0Row1763 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1763_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1764_sub : n41SharedS10A5L5R127J101T3Kind0Row1764 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1764_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1765_sub : n41SharedS10A5L5R127J101T3Kind0Row1765 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1765_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1768_sub : n41SharedS10A5L5R127J101T3Kind0Row1768 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1768_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1773_sub : n41SharedS10A5L5R127J101T3Kind0Row1773 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1773_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1774_sub : n41SharedS10A5L5R127J101T3Kind0Row1774 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1774_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row1775_sub : n41SharedS10A5L5R127J101T3Kind0Row1775 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk78_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row1775_sub
end ProofLab.Erdos1011N41
