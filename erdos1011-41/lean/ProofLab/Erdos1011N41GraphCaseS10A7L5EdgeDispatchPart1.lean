import ProofLab.Erdos1011N41GraphCaseS10A7L5EdgeDispatchBase
import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T3Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T4Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T5Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T6Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T7Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR509J229T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR511J229T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR511J485T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR511J485T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a7l5edge_context_dispatch_part1Types : List (Nat × Nat × Nat) := [(255, 229, 3), (255, 229, 4), (255, 229, 5), (255, 229, 6), (255, 229, 7), (509, 229, 2), (511, 229, 2), (511, 485, 2), (511, 485, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a7l5edge_context_dispatch_part1 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a7l5edge_context_dispatch_part1Types) : erdos1011_n41_s10a7l5edge_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A7L5EdgeClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2)
  simp only [erdos1011_n41_s10a7l5edge_context_dispatch_part1Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R255J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R255J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R255J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R255J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R255J229t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R509J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R511J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R511J485t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R511J485t3_infeasible
#print axioms erdos1011_n41_s10a7l5edge_context_dispatch_part1

end ProofLab.Erdos1011N41
