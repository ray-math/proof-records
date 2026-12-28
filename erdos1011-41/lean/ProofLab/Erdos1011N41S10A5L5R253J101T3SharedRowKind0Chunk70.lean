import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T3Kind0Row1813 : Erdos1011Row := ⟨[(8, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1814 : Erdos1011Row := ⟨[(9, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1815 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1819 : Erdos1011Row := ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1823 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1826 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1829 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1830 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1835 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1837 : Erdos1011Row := ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1840 : Erdos1011Row := ⟨[(14, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T3Kind0Row1841 : Erdos1011Row := ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T3Kind0Chunk70 : List Erdos1011Row := [n41SharedS10A5L5R253J101T3Kind0Row1813,n41SharedS10A5L5R253J101T3Kind0Row1814,n41SharedS10A5L5R253J101T3Kind0Row1815,n41SharedS10A5L5R253J101T3Kind0Row1819,n41SharedS10A5L5R253J101T3Kind0Row1823,n41SharedS10A5L5R253J101T3Kind0Row1826,n41SharedS10A5L5R253J101T3Kind0Row1829,n41SharedS10A5L5R253J101T3Kind0Row1830,n41SharedS10A5L5R253J101T3Kind0Row1835,n41SharedS10A5L5R253J101T3Kind0Row1837,n41SharedS10A5L5R253J101T3Kind0Row1840,n41SharedS10A5L5R253J101T3Kind0Row1841]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T3Kind0Chunk70_eq : n41SharedS10A5L5R253J101T3Kind0Chunk70 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 3) [1813, 1814, 1815, 1819, 1823, 1826, 1829, 1830, 1835, 1837, 1840, 1841] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T3Kind0Chunk70_sub : ∀ r ∈ n41SharedS10A5L5R253J101T3Kind0Chunk70, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T3Kind0Chunk70_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T3Kind0Row1813_sub : n41SharedS10A5L5R253J101T3Kind0Row1813 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1813_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1814_sub : n41SharedS10A5L5R253J101T3Kind0Row1814 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1814_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1815_sub : n41SharedS10A5L5R253J101T3Kind0Row1815 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1815_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1819_sub : n41SharedS10A5L5R253J101T3Kind0Row1819 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1819_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1823_sub : n41SharedS10A5L5R253J101T3Kind0Row1823 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1823_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1826_sub : n41SharedS10A5L5R253J101T3Kind0Row1826 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1826_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1829_sub : n41SharedS10A5L5R253J101T3Kind0Row1829 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1829_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1830_sub : n41SharedS10A5L5R253J101T3Kind0Row1830 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1830_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1835_sub : n41SharedS10A5L5R253J101T3Kind0Row1835 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1835_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1837_sub : n41SharedS10A5L5R253J101T3Kind0Row1837 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1837_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1840_sub : n41SharedS10A5L5R253J101T3Kind0Row1840 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1840_sub
theorem n41SharedS10A5L5R253J101T3Kind0Row1841_sub : n41SharedS10A5L5R253J101T3Kind0Row1841 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 3 := by
  apply n41SharedS10A5L5R253J101T3Kind0Chunk70_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T3Kind0Row1841_sub
end ProofLab.Erdos1011N41
