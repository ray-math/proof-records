import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1762 : Erdos1011Row := ⟨[(59, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1764 : Erdos1011Row := ⟨[(69, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1767 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1769 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1773 : Erdos1011Row := ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1774 : Erdos1011Row := ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1775 : Erdos1011Row := ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1782 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1784 : Erdos1011Row := ⟨[(28, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1788 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1789 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1790 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk42 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1762,n41SharedS10A6L5StarR511J229T2Kind0Row1764,n41SharedS10A6L5StarR511J229T2Kind0Row1767,n41SharedS10A6L5StarR511J229T2Kind0Row1769,n41SharedS10A6L5StarR511J229T2Kind0Row1773,n41SharedS10A6L5StarR511J229T2Kind0Row1774,n41SharedS10A6L5StarR511J229T2Kind0Row1775,n41SharedS10A6L5StarR511J229T2Kind0Row1782,n41SharedS10A6L5StarR511J229T2Kind0Row1784,n41SharedS10A6L5StarR511J229T2Kind0Row1788,n41SharedS10A6L5StarR511J229T2Kind0Row1789,n41SharedS10A6L5StarR511J229T2Kind0Row1790]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk42_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1762, 1764, 1767, 1769, 1773, 1774, 1775, 1782, 1784, 1788, 1789, 1790] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk42, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk42_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1762_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1762 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1762_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1764_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1764 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1764_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1767_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1767 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1767_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1769_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1769 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1769_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1773_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1773 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1773_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1774_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1774 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1774_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1775_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1775 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1775_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1782_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1782 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1782_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1784_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1784 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1784_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1788_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1788 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1788_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1789_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1789 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1789_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1790_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1790 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1790_sub
end ProofLab.Erdos1011N41
