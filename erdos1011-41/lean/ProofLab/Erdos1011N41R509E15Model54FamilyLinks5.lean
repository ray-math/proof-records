import ProofLab.Erdos1011N41StructuredAllRows
import ProofLab.Erdos1011N41StructuredIndexGeneral
import ProofLab.Erdos1011N41R509E15Model54Leaves5
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R509E15M54_case10_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R509E15Model54Edges erdos1011N41R509E15Model54Fams 57 509 58 [786] [1] 14 15,
    ∀ p ∈ r.coeffs, p.1 < 512 := by
  unfold erdos1011StructuredRowsWithFams
  intro r hr p hp
  have h := structured_zero_rows_index_bound (by decide : (58-57:Nat)-[1].sum=0) r hr p hp
  have hm : 3 * (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges).length ≤ 512 := by
    rw [← erdos1011N41R509E15Model54_U_eq]
    decide
  exact lt_of_lt_of_le h hm

theorem erdos1011N41R509E15M54_case10_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges)
      erdos1011N41R509E15Model54Fams 57 509 58 [786] [1] 14 15 A B P) : False := by
  apply erdos1011N41R509E15StructuredM54_case10_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R509E15M54_case10_indices


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R509E15M54_case11_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R509E15Model54Edges erdos1011N41R509E15Model54Fams 57 509 58 [786] [1] 15 14,
    ∀ p ∈ r.coeffs, p.1 < 512 := by
  unfold erdos1011StructuredRowsWithFams
  intro r hr p hp
  have h := structured_zero_rows_index_bound (by decide : (58-57:Nat)-[1].sum=0) r hr p hp
  have hm : 3 * (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges).length ≤ 512 := by
    rw [← erdos1011N41R509E15Model54_U_eq]
    decide
  exact lt_of_lt_of_le h hm

theorem erdos1011N41R509E15M54_case11_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges)
      erdos1011N41R509E15Model54Fams 57 509 58 [786] [1] 15 14 A B P) : False := by
  apply erdos1011N41R509E15StructuredM54_case11_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R509E15Model54Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R509E15M54_case11_indices


#print axioms erdos1011N41R509E15M54_case10_indices
#print axioms erdos1011N41R509E15M54_case10_family_infeasible
#print axioms erdos1011N41R509E15M54_case11_indices
#print axioms erdos1011N41R509E15M54_case11_family_infeasible
end ProofLab.Erdos1011N41
