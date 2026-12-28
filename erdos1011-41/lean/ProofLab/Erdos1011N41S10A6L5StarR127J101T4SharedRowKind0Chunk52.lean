import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row1735 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1740 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1746 : Erdos1011Row := ⟨[(59, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1748 : Erdos1011Row := ⟨[(69, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1755 : Erdos1011Row := ⟨[(29, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1761 : Erdos1011Row := ⟨[(57, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1764 : Erdos1011Row := ⟨[(69, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1768 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1769 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row1770 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row1735,n41SharedS10A6L5StarR127J101T4Kind0Row1736,n41SharedS10A6L5StarR127J101T4Kind0Row1737,n41SharedS10A6L5StarR127J101T4Kind0Row1740,n41SharedS10A6L5StarR127J101T4Kind0Row1746,n41SharedS10A6L5StarR127J101T4Kind0Row1748,n41SharedS10A6L5StarR127J101T4Kind0Row1755,n41SharedS10A6L5StarR127J101T4Kind0Row1761,n41SharedS10A6L5StarR127J101T4Kind0Row1764,n41SharedS10A6L5StarR127J101T4Kind0Row1768,n41SharedS10A6L5StarR127J101T4Kind0Row1769,n41SharedS10A6L5StarR127J101T4Kind0Row1770]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk52_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [1735, 1736, 1737, 1740, 1746, 1748, 1755, 1761, 1764, 1768, 1769, 1770] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk52, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1735_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1735 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1735_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1736_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1736 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1736_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1737_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1737 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1737_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1740_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1740 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1740_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1746_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1746 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1746_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1748_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1748 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1748_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1755_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1755 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1755_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1761_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1761 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1761_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1764_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1764 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1764_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1768_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1768 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1768_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1769_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1769 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1769_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row1770_sub : n41SharedS10A6L5StarR127J101T4Kind0Row1770 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row1770_sub
end ProofLab.Erdos1011N41
