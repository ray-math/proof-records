import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind0Row1815 : Erdos1011Row := ⟨[(36, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1817 : Erdos1011Row := ⟨[(39, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1819 : Erdos1011Row := ⟨[(69, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1823 : Erdos1011Row := ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1826 : Erdos1011Row := ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1827 : Erdos1011Row := ⟨[(38, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1828 : Erdos1011Row := ⟨[(39, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1829 : Erdos1011Row := ⟨[(68, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1830 : Erdos1011Row := ⟨[(69, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1833 : Erdos1011Row := ⟨[(46, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1834 : Erdos1011Row := ⟨[(48, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind0Row1835 : Erdos1011Row := ⟨[(49, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind0Chunk77 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind0Row1815,n41SharedS10A5L5R127J101T2Kind0Row1817,n41SharedS10A5L5R127J101T2Kind0Row1819,n41SharedS10A5L5R127J101T2Kind0Row1823,n41SharedS10A5L5R127J101T2Kind0Row1826,n41SharedS10A5L5R127J101T2Kind0Row1827,n41SharedS10A5L5R127J101T2Kind0Row1828,n41SharedS10A5L5R127J101T2Kind0Row1829,n41SharedS10A5L5R127J101T2Kind0Row1830,n41SharedS10A5L5R127J101T2Kind0Row1833,n41SharedS10A5L5R127J101T2Kind0Row1834,n41SharedS10A5L5R127J101T2Kind0Row1835]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind0Chunk77_eq : n41SharedS10A5L5R127J101T2Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 2) [1815, 1817, 1819, 1823, 1826, 1827, 1828, 1829, 1830, 1833, 1834, 1835] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind0Chunk77_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind0Chunk77, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind0Chunk77_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind0Row1815_sub : n41SharedS10A5L5R127J101T2Kind0Row1815 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1815_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1817_sub : n41SharedS10A5L5R127J101T2Kind0Row1817 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1817_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1819_sub : n41SharedS10A5L5R127J101T2Kind0Row1819 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1819_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1823_sub : n41SharedS10A5L5R127J101T2Kind0Row1823 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1823_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1826_sub : n41SharedS10A5L5R127J101T2Kind0Row1826 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1826_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1827_sub : n41SharedS10A5L5R127J101T2Kind0Row1827 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1827_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1828_sub : n41SharedS10A5L5R127J101T2Kind0Row1828 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1828_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1829_sub : n41SharedS10A5L5R127J101T2Kind0Row1829 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1829_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1830_sub : n41SharedS10A5L5R127J101T2Kind0Row1830 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1830_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1833_sub : n41SharedS10A5L5R127J101T2Kind0Row1833 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1833_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1834_sub : n41SharedS10A5L5R127J101T2Kind0Row1834 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1834_sub
theorem n41SharedS10A5L5R127J101T2Kind0Row1835_sub : n41SharedS10A5L5R127J101T2Kind0Row1835 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind0Row1835_sub
end ProofLab.Erdos1011N41
