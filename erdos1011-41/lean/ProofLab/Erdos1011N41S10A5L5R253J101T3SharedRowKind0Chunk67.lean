import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1746 : Erdos1011Row := ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1747 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1750 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1753 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1754 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1759 : Erdos1011Row := ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1760 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1763 : Erdos1011Row := ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1765 : Erdos1011Row := ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1767 : Erdos1011Row := ⟨[(932, (1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1768 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1769 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk67 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1746,n41SharedS10A5L5R253J101T3Kind0Row1747,n41SharedS10A5L5R253J101T3Kind0Row1750,n41SharedS10A5L5R253J101T3Kind0Row1753,n41SharedS10A5L5R253J101T3Kind0Row1754,n41SharedS10A5L5R253J101T3Kind0Row1759,n41SharedS10A5L5R253J101T3Kind0Row1760,n41SharedS10A5L5R253J101T3Kind0Row1763,n41SharedS10A5L5R253J101T3Kind0Row1765,n41SharedS10A5L5R253J101T3Kind0Row1767,n41SharedS10A5L5R253J101T3Kind0Row1768,n41SharedS10A5L5R253J101T3Kind0Row1769]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk67_eq : n41SharedS10A5L5R253J101T3Kind0Chunk67 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1746, 1747, 1750, 1753, 1754, 1759, 1760, 1763, 1765, 1767, 1768, 1769] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk67_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk67, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk67_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1746_sub : n41SharedS10A5L5R253J101T3Kind0Row1746 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1746_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1747_sub : n41SharedS10A5L5R253J101T3Kind0Row1747 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1747_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1750_sub : n41SharedS10A5L5R253J101T3Kind0Row1750 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1750_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1753_sub : n41SharedS10A5L5R253J101T3Kind0Row1753 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1753_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1754_sub : n41SharedS10A5L5R253J101T3Kind0Row1754 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1754_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1759_sub : n41SharedS10A5L5R253J101T3Kind0Row1759 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1759_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1760_sub : n41SharedS10A5L5R253J101T3Kind0Row1760 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1760_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1763_sub : n41SharedS10A5L5R253J101T3Kind0Row1763 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1763_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1765_sub : n41SharedS10A5L5R253J101T3Kind0Row1765 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1765_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1767_sub : n41SharedS10A5L5R253J101T3Kind0Row1767 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1767_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1768_sub : n41SharedS10A5L5R253J101T3Kind0Row1768 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1768_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1769_sub : n41SharedS10A5L5R253J101T3Kind0Row1769 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk67_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1769_sub
end ProofLab.Erdos1011N41
