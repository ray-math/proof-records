import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchBase
import ProofLab.Erdos1011N41S10A5L7R501J405T4Assembly
import ProofLab.Erdos1011N41S10A5L7R501J405T5Assembly
import ProofLab.Erdos1011N41S10A5L7R447J405T2Assembly
import ProofLab.Erdos1011N41S10A5L7R447J405T3Assembly
import ProofLab.Erdos1011N41S10A5L7R447J405T4Assembly
import ProofLab.Erdos1011N41S10A5L7R503J405T3Assembly
import ProofLab.Erdos1011N41S10A5L7R503J405T4Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R503J405T5
import ProofLab.Erdos1011N41S10A5L7R503J405T6Assembly
import ProofLab.Erdos1011N41S10A5L7R503J405T7Assembly
import ProofLab.Erdos1011N41S10A5L7R983J405T2Assembly
import ProofLab.Erdos1011N41S10A5L7R1013J405T3Assembly
import ProofLab.Erdos1011N41S10A5L7R511J405T2Assembly
import ProofLab.Erdos1011N41S10A5L7R511J405T3Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R511J405T4
import ProofLab.Erdos1011N41S10A5L7R511J405T5Assembly
import ProofLab.Erdos1011N41S10A5L7R511J405T6Assembly
import ProofLab.Erdos1011N41S10A5L7R1015J405T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l7_context_dispatch_part4Types : List (Nat × Nat × Nat) := [(501, 405, 4), (501, 405, 5), (447, 405, 2), (447, 405, 3), (447, 405, 4), (503, 405, 2), (503, 405, 3), (503, 405, 4), (503, 405, 5), (503, 405, 6), (503, 405, 7), (983, 405, 2), (1013, 405, 2), (1013, 405, 3), (511, 405, 2), (511, 405, 3), (511, 405, 4), (511, 405, 5), (511, 405, 6), (1015, 405, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch_part4 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l7_context_dispatch_part4Types) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L7Closed p.1 p.2.1 p.2.2 ∨ p = (503,405,2) ∨ p = (1013,405,2)
  simp only [erdos1011_n41_s10a5l7_context_dispatch_part4Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J405t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J405t4_infeasible
  · subst p
    exact Or.inr (Or.inl rfl)
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R503J405t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J405t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J405t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R983J405t2_infeasible
  · subst p
    exact Or.inr (Or.inr (rfl))
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R1013J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R511J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R511J405t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R511J405t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R511J405t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R511J405t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R1015J405t2_infeasible
#print axioms erdos1011_n41_s10a5l7_context_dispatch_part4

end ProofLab.Erdos1011N41
