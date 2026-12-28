import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1802 : Erdos1011Row := ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1803 : Erdos1011Row := ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1804 : Erdos1011Row := ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1805 : Erdos1011Row := ⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1806 : Erdos1011Row := ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1807 : Erdos1011Row := ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1808 : Erdos1011Row := ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1809 : Erdos1011Row := ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1810 : Erdos1011Row := ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1811 : Erdos1011Row := ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1812 : Erdos1011Row := ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1813 : Erdos1011Row := ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk84 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1802,n41SharedS10A6L5StarR127J101T2Kind0Row1803,n41SharedS10A6L5StarR127J101T2Kind0Row1804,n41SharedS10A6L5StarR127J101T2Kind0Row1805,n41SharedS10A6L5StarR127J101T2Kind0Row1806,n41SharedS10A6L5StarR127J101T2Kind0Row1807,n41SharedS10A6L5StarR127J101T2Kind0Row1808,n41SharedS10A6L5StarR127J101T2Kind0Row1809,n41SharedS10A6L5StarR127J101T2Kind0Row1810,n41SharedS10A6L5StarR127J101T2Kind0Row1811,n41SharedS10A6L5StarR127J101T2Kind0Row1812,n41SharedS10A6L5StarR127J101T2Kind0Row1813]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk84_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk84, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk84_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1802_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1802 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1802_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1803_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1803 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1803_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1804_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1804 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1804_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1805_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1805 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1805_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1806_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1806 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1806_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1807_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1807 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1807_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1808_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1808 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1808_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1809_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1809 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1809_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1810_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1810 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1810_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1811_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1811 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1811_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1812_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1812 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1812_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1813_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1813 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1813_sub
end ProofLab.Erdos1011N41
