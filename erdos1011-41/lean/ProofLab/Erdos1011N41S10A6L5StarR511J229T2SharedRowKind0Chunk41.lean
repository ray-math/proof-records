import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR511J229T2Kind0Row1714 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1715 : Erdos1011Row := ⟨[(37, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1726 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1738 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1741 : Erdos1011Row := ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1755 : Erdos1011Row := ⟨[(29, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1756 : Erdos1011Row := ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1757 : Erdos1011Row := ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR511J229T2Kind0Row1758 : Erdos1011Row := ⟨[(47, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR511J229T2Kind0Chunk41 : List Erdos1011Row := [n41SharedS10A6L5StarR511J229T2Kind0Row1714,n41SharedS10A6L5StarR511J229T2Kind0Row1715,n41SharedS10A6L5StarR511J229T2Kind0Row1725,n41SharedS10A6L5StarR511J229T2Kind0Row1726,n41SharedS10A6L5StarR511J229T2Kind0Row1736,n41SharedS10A6L5StarR511J229T2Kind0Row1737,n41SharedS10A6L5StarR511J229T2Kind0Row1738,n41SharedS10A6L5StarR511J229T2Kind0Row1741,n41SharedS10A6L5StarR511J229T2Kind0Row1755,n41SharedS10A6L5StarR511J229T2Kind0Row1756,n41SharedS10A6L5StarR511J229T2Kind0Row1757,n41SharedS10A6L5StarR511J229T2Kind0Row1758]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk41_eq : n41SharedS10A6L5StarR511J229T2Kind0Chunk41 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 511 229 2) [1714, 1715, 1725, 1726, 1736, 1737, 1738, 1741, 1755, 1756, 1757, 1758] := by
  decide +kernel
theorem n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub : ∀ r ∈ n41SharedS10A6L5StarR511J229T2Kind0Chunk41, r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR511J229T2Kind0Chunk41_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1714_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1714 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1714_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1715_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1715 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1715_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1725_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1725 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1725_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1726_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1726 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1726_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1736_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1736 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1736_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1737_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1737 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1737_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1738_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1738 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1738_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1741_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1741 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1741_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1755_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1755 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1755_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1756_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1756 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1756_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1757_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1757 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1757_sub
theorem n41SharedS10A6L5StarR511J229T2Kind0Row1758_sub : n41SharedS10A6L5StarR511J229T2Kind0Row1758 ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 := by
  apply n41SharedS10A6L5StarR511J229T2Kind0Chunk41_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR511J229T2Kind0Row1758_sub
end ProofLab.Erdos1011N41
