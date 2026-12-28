import ProofLab.Erdos1011N41StructuredAllRows
import ProofLab.Erdos1011N41StructuredIndexGeneral
import ProofLab.Erdos1011N41R255E10Model30Leaves26
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R255E10M30_case52_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R255E10Model30Edges erdos1011N41R255E10Model30Fams 62 255 63 [869] [1] 14 15,
    ∀ p ∈ r.coeffs, p.1 < 1024 := by
  unfold erdos1011StructuredRowsWithFams
  intro r hr p hp
  have h := structured_zero_rows_index_bound (by decide : (63-62:Nat)-[1].sum=0) r hr p hp
  have hm : 3 * (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges).length ≤ 1024 := by
    rw [← erdos1011N41R255E10Model30_U_eq]
    decide
  exact lt_of_lt_of_le h hm

theorem erdos1011N41R255E10M30_case52_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges)
      erdos1011N41R255E10Model30Fams 62 255 63 [869] [1] 14 15 A B P) : False := by
  apply erdos1011N41R255E10StructuredM30_case52_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R255E10M30_case52_indices


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R255E10M30_case53_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R255E10Model30Edges erdos1011N41R255E10Model30Fams 62 255 63 [869] [1] 15 14,
    ∀ p ∈ r.coeffs, p.1 < 1024 := by
  unfold erdos1011StructuredRowsWithFams
  intro r hr p hp
  have h := structured_zero_rows_index_bound (by decide : (63-62:Nat)-[1].sum=0) r hr p hp
  have hm : 3 * (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges).length ≤ 1024 := by
    rw [← erdos1011N41R255E10Model30_U_eq]
    decide
  exact lt_of_lt_of_le h hm

theorem erdos1011N41R255E10M30_case53_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges)
      erdos1011N41R255E10Model30Fams 62 255 63 [869] [1] 15 14 A B P) : False := by
  apply erdos1011N41R255E10StructuredM30_case53_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R255E10Model30Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R255E10M30_case53_indices


#print axioms erdos1011N41R255E10M30_case52_indices
#print axioms erdos1011N41R255E10M30_case52_family_infeasible
#print axioms erdos1011N41R255E10M30_case53_indices
#print axioms erdos1011N41R255E10M30_case53_family_infeasible
end ProofLab.Erdos1011N41
