import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1807 : Erdos1011Row := ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1808 : Erdos1011Row := ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1809 : Erdos1011Row := ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1810 : Erdos1011Row := ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1811 : Erdos1011Row := ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1812 : Erdos1011Row := ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1813 : Erdos1011Row := ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1814 : Erdos1011Row := ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1815 : Erdos1011Row := ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1816 : Erdos1011Row := ⟨[(888, (1 : Int)), (24, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1819 : Erdos1011Row := ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1820 : Erdos1011Row := ⟨[(48, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk55 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1807,n41SharedS10A6L5StarR127J101T4Kind0Row1808,n41SharedS10A6L5StarR127J101T4Kind0Row1809,n41SharedS10A6L5StarR127J101T4Kind0Row1810,n41SharedS10A6L5StarR127J101T4Kind0Row1811,n41SharedS10A6L5StarR127J101T4Kind0Row1812,n41SharedS10A6L5StarR127J101T4Kind0Row1813,n41SharedS10A6L5StarR127J101T4Kind0Row1814,n41SharedS10A6L5StarR127J101T4Kind0Row1815,n41SharedS10A6L5StarR127J101T4Kind0Row1816,n41SharedS10A6L5StarR127J101T4Kind0Row1819,n41SharedS10A6L5StarR127J101T4Kind0Row1820]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk55_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1819, 1820] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk55, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk55_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1807_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1807 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1807_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1808_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1808 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1808_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1809_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1809 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1809_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1810_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1810 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1810_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1811_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1811 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1811_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1812_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1812 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1812_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1813_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1813 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1813_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1814_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1814 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1814_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1815_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1815 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1815_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1816_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1816 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1816_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1819_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1819 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1819_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1820_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1820 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1820_sub
end ProofLab.Erdos1011N41
