import ProofLab.Erdos1011N41GraphCaseS10A6L7EdgeDispatchBase
import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T5Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR503J405T6Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T5Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR1023J917T1Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l7edge_context_dispatch_part2Types : List (Nat × Nat × Nat) := [(447, 405, 4), (503, 405, 2), (503, 405, 3), (503, 405, 4), (503, 405, 5), (503, 405, 6), (511, 405, 2), (511, 405, 3), (511, 405, 4), (511, 405, 5), (1023, 917, 1)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l7edge_context_dispatch_part2 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l7edge_context_dispatch_part2Types) : erdos1011_n41_s10a6l7edge_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L7EdgeClosed p.1 p.2.1 p.2.2 ∨ p = (503,405,2)
  simp only [erdos1011_n41_s10a6l7edge_context_dispatch_part2Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R447J405t4_infeasible
  · subst p
    exact Or.inr (rfl)
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R503J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R503J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R503J405t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R503J405t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R511J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R511J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R511J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R511J405t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R1023J917t1_infeasible
#print axioms erdos1011_n41_s10a6l7edge_context_dispatch_part2

end ProofLab.Erdos1011N41
