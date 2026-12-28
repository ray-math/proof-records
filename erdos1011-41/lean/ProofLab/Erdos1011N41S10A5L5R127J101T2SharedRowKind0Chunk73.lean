import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1739 : Erdos1011Row := ⟨[(45, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1740 : Erdos1011Row := ⟨[(48, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1741 : Erdos1011Row := ⟨[(49, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1742 : Erdos1011Row := ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1743 : Erdos1011Row := ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1746 : Erdos1011Row := ⟨[(14, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1747 : Erdos1011Row := ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1750 : Erdos1011Row := ⟨[(45, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1751 : Erdos1011Row := ⟨[(48, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1752 : Erdos1011Row := ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1753 : Erdos1011Row := ⟨[(58, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1754 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk73 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1739,n41SharedS10A5L5R127J101T2Kind0Row1740,n41SharedS10A5L5R127J101T2Kind0Row1741,n41SharedS10A5L5R127J101T2Kind0Row1742,n41SharedS10A5L5R127J101T2Kind0Row1743,n41SharedS10A5L5R127J101T2Kind0Row1746,n41SharedS10A5L5R127J101T2Kind0Row1747,n41SharedS10A5L5R127J101T2Kind0Row1750,n41SharedS10A5L5R127J101T2Kind0Row1751,n41SharedS10A5L5R127J101T2Kind0Row1752,n41SharedS10A5L5R127J101T2Kind0Row1753,n41SharedS10A5L5R127J101T2Kind0Row1754]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk73_eq : n41SharedS10A5L5R127J101T2Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1739, 1740, 1741, 1742, 1743, 1746, 1747, 1750, 1751, 1752, 1753, 1754] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk73_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk73, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk73_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1739_sub : n41SharedS10A5L5R127J101T2Kind0Row1739 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1739_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1740_sub : n41SharedS10A5L5R127J101T2Kind0Row1740 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1740_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1741_sub : n41SharedS10A5L5R127J101T2Kind0Row1741 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1741_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1742_sub : n41SharedS10A5L5R127J101T2Kind0Row1742 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1742_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1743_sub : n41SharedS10A5L5R127J101T2Kind0Row1743 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1743_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1746_sub : n41SharedS10A5L5R127J101T2Kind0Row1746 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1746_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1747_sub : n41SharedS10A5L5R127J101T2Kind0Row1747 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1747_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1750_sub : n41SharedS10A5L5R127J101T2Kind0Row1750 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1750_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1751_sub : n41SharedS10A5L5R127J101T2Kind0Row1751 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1751_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1752_sub : n41SharedS10A5L5R127J101T2Kind0Row1752 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1752_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1753_sub : n41SharedS10A5L5R127J101T2Kind0Row1753 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1753_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1754_sub : n41SharedS10A5L5R127J101T2Kind0Row1754 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1754_sub
end ProofLab.Erdos1011N41
