import ProofLab.Erdos1011N41StructuredAllRows
import ProofLab.Erdos1011N41R503E15Model12Leaves4
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R503E15M12_case8_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R503E15Model12Edges erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 14 15,
    ∀ p ∈ r.coeffs, p.1 < 512 := by
  have h : (erdos1011StructuredRowsWithFams 10 erdos1011N41R503E15Model12Edges erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 14 15).all
      (fun r => r.coeffs.all fun p => p.1 < 512) = true := by decide +kernel
  intro r hr p hp
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 p hp
  exact of_decide_eq_true h2

theorem erdos1011N41R503E15M12_case8_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R503E15Model12Edges)
      erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 14 15 A B P) : False := by
  apply erdos1011N41R503E15StructuredM12_case8_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R503E15Model12Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R503E15M12_case8_indices


set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem erdos1011N41R503E15M12_case9_indices :
    ∀ r ∈ erdos1011StructuredRowsWithFams 10 erdos1011N41R503E15Model12Edges erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 15 14,
    ∀ p ∈ r.coeffs, p.1 < 512 := by
  have h : (erdos1011StructuredRowsWithFams 10 erdos1011N41R503E15Model12Edges erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 15 14).all
      (fun r => r.coeffs.all fun p => p.1 < 512) = true := by decide +kernel
  intro r hr p hp
  have h1 := List.all_eq_true.mp h r hr
  have h2 := List.all_eq_true.mp h1 p hp
  exact of_decide_eq_true h2

theorem erdos1011N41R503E15M12_case9_family_infeasible (A B P : Finset Nat)
    (h : StructuredZeroExcessHyp 10 (erdos1011IndepMasks 10 erdos1011N41R503E15Model12Edges)
      erdos1011N41R503E15Model12Fams 57 503 58 [584] [1] 15 14 A B P) : False := by
  apply erdos1011N41R503E15StructuredM12_case9_leaf0_infeasible
    (structuredIndVal (erdos1011IndepMasks 10 erdos1011N41R503E15Model12Edges) A B P)
  · exact structured_zero_excess_all_rows h
  · exact structuredIndVal_bounds A B P h.zero
  · exact erdos1011N41R503E15M12_case9_indices


#print axioms erdos1011N41R503E15M12_case8_indices
#print axioms erdos1011N41R503E15M12_case8_family_infeasible
#print axioms erdos1011N41R503E15M12_case9_indices
#print axioms erdos1011N41R503E15M12_case9_family_infeasible
end ProofLab.Erdos1011N41
