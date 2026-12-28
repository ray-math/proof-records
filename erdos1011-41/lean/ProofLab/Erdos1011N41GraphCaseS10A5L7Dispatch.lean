import ProofLab.Erdos1011PriceN41S10A5L7TypeBound
import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchPart0
import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchPart1
import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchPart2
import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchPart3
import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchPart4
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch (p : Nat × Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L7TypeBoundTypes) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change p ∈ (erdos1011_n41_s10a5l7_context_dispatch_part0Types ++ (erdos1011_n41_s10a5l7_context_dispatch_part1Types ++ (erdos1011_n41_s10a5l7_context_dispatch_part2Types ++ (erdos1011_n41_s10a5l7_context_dispatch_part3Types ++ erdos1011_n41_s10a5l7_context_dispatch_part4Types)))) at h
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l7_context_dispatch_part0 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l7_context_dispatch_part1 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l7_context_dispatch_part2 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l7_context_dispatch_part3 p hc
  exact erdos1011_n41_s10a5l7_context_dispatch_part4 p h
#print axioms erdos1011_n41_s10a5l7_context_dispatch
end ProofLab.Erdos1011N41
