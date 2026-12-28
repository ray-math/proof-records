import ProofLab.Erdos1011PriceN41S10A6L5StarTypeBound
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchPart0
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchPart1
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchPart2
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchPart3
import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchPart4
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch (p : Nat × Nat × Nat) (h : p ∈ erdos1011PriceN41S10A6L5StarTypeBoundTypes) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change p ∈ (erdos1011_n41_s10a6l5star_context_dispatch_part0Types ++ (erdos1011_n41_s10a6l5star_context_dispatch_part1Types ++ (erdos1011_n41_s10a6l5star_context_dispatch_part2Types ++ (erdos1011_n41_s10a6l5star_context_dispatch_part3Types ++ erdos1011_n41_s10a6l5star_context_dispatch_part4Types)))) at h
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a6l5star_context_dispatch_part0 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a6l5star_context_dispatch_part1 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a6l5star_context_dispatch_part2 p hc
  rcases List.mem_append.mp h with hc | h
  · exact erdos1011_n41_s10a6l5star_context_dispatch_part3 p hc
  exact erdos1011_n41_s10a6l5star_context_dispatch_part4 p h
#print axioms erdos1011_n41_s10a6l5star_context_dispatch
end ProofLab.Erdos1011N41
