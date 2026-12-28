import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchBase
import ProofLab.Erdos1011N41S10A5L5R511J481T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l5_context_dispatch_part5Types : List (Nat × Nat × Nat) := [(511, 481, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch_part5 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l5_context_dispatch_part5Types) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a5l5_context_dispatch_part5Types,List.mem_cons,List.not_mem_nil,or_false] at h
  subst p
  exact Or.inl erdos1011_lp_n41_s10a5l5_R511J481t2_infeasible
#print axioms erdos1011_n41_s10a5l5_context_dispatch_part5

end ProofLab.Erdos1011N41
