import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1758 : Erdos1011Row := ⟨[(47, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1759 : Erdos1011Row := ⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1761 : Erdos1011Row := ⟨[(57, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1762 : Erdos1011Row := ⟨[(59, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1763 : Erdos1011Row := ⟨[(67, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1764 : Erdos1011Row := ⟨[(69, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1766 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1767 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1768 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1769 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1770 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1771 : Erdos1011Row := ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk81 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1758,n41SharedS10A6L5StarR127J101T2Kind0Row1759,n41SharedS10A6L5StarR127J101T2Kind0Row1761,n41SharedS10A6L5StarR127J101T2Kind0Row1762,n41SharedS10A6L5StarR127J101T2Kind0Row1763,n41SharedS10A6L5StarR127J101T2Kind0Row1764,n41SharedS10A6L5StarR127J101T2Kind0Row1766,n41SharedS10A6L5StarR127J101T2Kind0Row1767,n41SharedS10A6L5StarR127J101T2Kind0Row1768,n41SharedS10A6L5StarR127J101T2Kind0Row1769,n41SharedS10A6L5StarR127J101T2Kind0Row1770,n41SharedS10A6L5StarR127J101T2Kind0Row1771]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk81_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk81 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1758, 1759, 1761, 1762, 1763, 1764, 1766, 1767, 1768, 1769, 1770, 1771] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk81, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk81_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1758_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1758 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1758_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1759_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1759 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1759_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1761_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1761 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1761_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1762_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1762 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1762_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1763_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1763 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1763_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1764_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1764 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1764_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1766_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1766 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1766_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1767_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1767 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1767_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1768_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1768 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1768_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1769_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1769 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1769_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1770_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1770 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1770_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1771_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1771 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk81_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1771_sub
end ProofLab.Erdos1011N41
