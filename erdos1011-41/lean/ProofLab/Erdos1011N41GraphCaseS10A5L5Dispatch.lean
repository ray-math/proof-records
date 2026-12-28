import ProofLab.Erdos1011PriceN41S10A5L5TypeBound
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart0
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart1
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart2
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart3
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart4
import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchPart5
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch (p : Nat × Nat × Nat) (h : p ∈ erdos1011PriceN41S10A5L5TypeBoundTypes) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change p ∈ (erdos1011_n41_s10a5l5_context_dispatch_part0Types ++ (erdos1011_n41_s10a5l5_context_dispatch_part1Types ++ (erdos1011_n41_s10a5l5_context_dispatch_part2Types ++ (erdos1011_n41_s10a5l5_context_dispatch_part3Types ++ (erdos1011_n41_s10a5l5_context_dispatch_part4Types ++ erdos1011_n41_s10a5l5_context_dispatch_part5Types))))) at h
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l5_context_dispatch_part0 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l5_context_dispatch_part1 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l5_context_dispatch_part2 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l5_context_dispatch_part3 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a5l5_context_dispatch_part4 p hc
  exact erdos1011_n41_s10a5l5_context_dispatch_part5 p h
#print axioms erdos1011_n41_s10a5l5_context_dispatch
end ProofLab.Erdos1011N41
