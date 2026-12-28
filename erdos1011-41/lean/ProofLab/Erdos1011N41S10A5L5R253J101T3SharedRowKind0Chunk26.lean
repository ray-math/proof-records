import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row817 : Erdos1011Row := ⟨[(47, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row821 : Erdos1011Row := ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row826 : Erdos1011Row := ⟨[(7, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row827 : Erdos1011Row := ⟨[(8, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row828 : Erdos1011Row := ⟨[(57, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row832 : Erdos1011Row := ⟨[(15, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row835 : Erdos1011Row := ⟨[(57, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row840 : Erdos1011Row := ⟨[(27, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row842 : Erdos1011Row := ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row848 : Erdos1011Row := ⟨[(7, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row849 : Erdos1011Row := ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row851 : Erdos1011Row := ⟨[(27, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row817,n41SharedS10A5L5R253J101T3Kind0Row821,n41SharedS10A5L5R253J101T3Kind0Row826,n41SharedS10A5L5R253J101T3Kind0Row827,n41SharedS10A5L5R253J101T3Kind0Row828,n41SharedS10A5L5R253J101T3Kind0Row832,n41SharedS10A5L5R253J101T3Kind0Row835,n41SharedS10A5L5R253J101T3Kind0Row840,n41SharedS10A5L5R253J101T3Kind0Row842,n41SharedS10A5L5R253J101T3Kind0Row848,n41SharedS10A5L5R253J101T3Kind0Row849,n41SharedS10A5L5R253J101T3Kind0Row851]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk26_eq : n41SharedS10A5L5R253J101T3Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [817, 821, 826, 827, 828, 832, 835, 840, 842, 848, 849, 851] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk26, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row817_sub : n41SharedS10A5L5R253J101T3Kind0Row817 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row817_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row821_sub : n41SharedS10A5L5R253J101T3Kind0Row821 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row821_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row826_sub : n41SharedS10A5L5R253J101T3Kind0Row826 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row826_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row827_sub : n41SharedS10A5L5R253J101T3Kind0Row827 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row827_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row828_sub : n41SharedS10A5L5R253J101T3Kind0Row828 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row828_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row832_sub : n41SharedS10A5L5R253J101T3Kind0Row832 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row832_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row835_sub : n41SharedS10A5L5R253J101T3Kind0Row835 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row835_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row840_sub : n41SharedS10A5L5R253J101T3Kind0Row840 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row840_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row842_sub : n41SharedS10A5L5R253J101T3Kind0Row842 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row842_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row848_sub : n41SharedS10A5L5R253J101T3Kind0Row848 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row848_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row849_sub : n41SharedS10A5L5R253J101T3Kind0Row849 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row849_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row851_sub : n41SharedS10A5L5R253J101T3Kind0Row851 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row851_sub
end ProofLab.Erdos1011N41
