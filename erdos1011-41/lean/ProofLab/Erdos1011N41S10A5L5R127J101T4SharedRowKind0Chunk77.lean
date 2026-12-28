import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row1754 : Erdos1011Row := ⟨[(59, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1760 : Erdos1011Row := ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1763 : Erdos1011Row := ⟨[(49, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1765 : Erdos1011Row := ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1767 : Erdos1011Row := ⟨[(932, (1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1768 : Erdos1011Row := ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1769 : Erdos1011Row := ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1770 : Erdos1011Row := ⟨[(89, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1773 : Erdos1011Row := ⟨[(8, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1774 : Erdos1011Row := ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1775 : Erdos1011Row := ⟨[(68, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row1776 : Erdos1011Row := ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk77 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row1754,n41SharedS10A5L5R127J101T4Kind0Row1760,n41SharedS10A5L5R127J101T4Kind0Row1763,n41SharedS10A5L5R127J101T4Kind0Row1765,n41SharedS10A5L5R127J101T4Kind0Row1767,n41SharedS10A5L5R127J101T4Kind0Row1768,n41SharedS10A5L5R127J101T4Kind0Row1769,n41SharedS10A5L5R127J101T4Kind0Row1770,n41SharedS10A5L5R127J101T4Kind0Row1773,n41SharedS10A5L5R127J101T4Kind0Row1774,n41SharedS10A5L5R127J101T4Kind0Row1775,n41SharedS10A5L5R127J101T4Kind0Row1776]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk77_eq : n41SharedS10A5L5R127J101T4Kind0Chunk77 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [1754, 1760, 1763, 1765, 1767, 1768, 1769, 1770, 1773, 1774, 1775, 1776] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk77_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk77, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk77_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row1754_sub : n41SharedS10A5L5R127J101T4Kind0Row1754 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1754_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1760_sub : n41SharedS10A5L5R127J101T4Kind0Row1760 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1760_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1763_sub : n41SharedS10A5L5R127J101T4Kind0Row1763 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1763_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1765_sub : n41SharedS10A5L5R127J101T4Kind0Row1765 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1765_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1767_sub : n41SharedS10A5L5R127J101T4Kind0Row1767 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1767_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1768_sub : n41SharedS10A5L5R127J101T4Kind0Row1768 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1768_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1769_sub : n41SharedS10A5L5R127J101T4Kind0Row1769 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1769_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1770_sub : n41SharedS10A5L5R127J101T4Kind0Row1770 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1770_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1773_sub : n41SharedS10A5L5R127J101T4Kind0Row1773 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1773_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1774_sub : n41SharedS10A5L5R127J101T4Kind0Row1774 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1774_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1775_sub : n41SharedS10A5L5R127J101T4Kind0Row1775 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1775_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row1776_sub : n41SharedS10A5L5R127J101T4Kind0Row1776 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk77_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row1776_sub
end ProofLab.Erdos1011N41
