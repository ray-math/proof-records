import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row1820 : Erdos1011Row := ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1821 : Erdos1011Row := ⟨[(49, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1822 : Erdos1011Row := ⟨[(89, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1823 : Erdos1011Row := ⟨[(900, (1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1824 : Erdos1011Row := ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1825 : Erdos1011Row := ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1826 : Erdos1011Row := ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1829 : Erdos1011Row := ⟨[(8, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1830 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1832 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1835 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row1837 : Erdos1011Row := ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk81 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row1820,n41SharedS10A6L5StarR127J101T3Kind0Row1821,n41SharedS10A6L5StarR127J101T3Kind0Row1822,n41SharedS10A6L5StarR127J101T3Kind0Row1823,n41SharedS10A6L5StarR127J101T3Kind0Row1824,n41SharedS10A6L5StarR127J101T3Kind0Row1825,n41SharedS10A6L5StarR127J101T3Kind0Row1826,n41SharedS10A6L5StarR127J101T3Kind0Row1829,n41SharedS10A6L5StarR127J101T3Kind0Row1830,n41SharedS10A6L5StarR127J101T3Kind0Row1832,n41SharedS10A6L5StarR127J101T3Kind0Row1835,n41SharedS10A6L5StarR127J101T3Kind0Row1837]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk81_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk81 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [1820, 1821, 1822, 1823, 1824, 1825, 1826, 1829, 1830, 1832, 1835, 1837] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk81, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk81_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1820_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1820 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1820_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1821_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1821 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1821_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1822_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1822 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1822_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1823_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1823 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1823_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1824_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1824 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1824_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1825_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1825 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1825_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1826_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1826 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1826_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1829_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1829 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1829_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1830_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1830 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1830_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1832_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1832 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1832_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1835_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1835 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1835_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row1837_sub : n41SharedS10A6L5StarR127J101T3Kind0Row1837 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row1837_sub
end ProofLab.Erdos1011N41
