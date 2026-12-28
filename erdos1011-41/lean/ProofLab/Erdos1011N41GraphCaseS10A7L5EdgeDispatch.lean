import ProofLab.Erdos1011PriceN41S10A7L5EdgeTypeBound
import ProofLab.Erdos1011N41GraphCaseS10A7L5EdgeDispatchPart0
import ProofLab.Erdos1011N41GraphCaseS10A7L5EdgeDispatchPart1
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a7l5edge_context_dispatch (p : Nat × Nat × Nat) (h : p ∈ erdos1011PriceN41S10A7L5EdgeTypeBoundTypes) : erdos1011_n41_s10a7l5edge_context_dispatch_result p := by
  change p ∈ (erdos1011_n41_s10a7l5edge_context_dispatch_part0Types ++ erdos1011_n41_s10a7l5edge_context_dispatch_part1Types) at h
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a7l5edge_context_dispatch_part0 p hc
  exact erdos1011_n41_s10a7l5edge_context_dispatch_part1 p h
#print axioms erdos1011_n41_s10a7l5edge_context_dispatch
end ProofLab.Erdos1011N41
