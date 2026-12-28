import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchBase
import ProofLab.Erdos1011N41S10A5L7R247J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R247J149T5Assembly
import ProofLab.Erdos1011N41S10A5L7R247J149T6Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R247J149T7
import ProofLab.Erdos1011N41S10A5L7R247J149T8Assembly
import ProofLab.Erdos1011N41S10A5L7R247J149T9Assembly
import ProofLab.Erdos1011N41S10A5L7R439J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R439J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R439J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R471J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R471J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R471J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R471J149T5Assembly
import ProofLab.Erdos1011N41S10A5L7R501J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R501J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R501J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R501J149T5Assembly
import ProofLab.Erdos1011N41S10A5L7R501J149T6Assembly
import ProofLab.Erdos1011N41S10A5L7R949J149T2Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R445J389T2
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l7_context_dispatch_part2Types : List (Nat × Nat × Nat) := [(247, 149, 4), (247, 149, 5), (247, 149, 6), (247, 149, 7), (247, 149, 8), (247, 149, 9), (439, 149, 2), (439, 149, 3), (439, 149, 4), (471, 149, 2), (471, 149, 3), (471, 149, 4), (471, 149, 5), (501, 149, 2), (501, 149, 3), (501, 149, 4), (501, 149, 5), (501, 149, 6), (949, 149, 2), (445, 389, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch_part2 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l7_context_dispatch_part2Types) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L7Closed p.1 p.2.1 p.2.2 ∨ p = (503,405,2) ∨ p = (1013,405,2)
  simp only [erdos1011_n41_s10a5l7_context_dispatch_part2Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R247J149t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t9_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R439J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R439J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R439J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R471J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R471J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R471J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R471J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J149t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R949J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R445J389t2_infeasible
#print axioms erdos1011_n41_s10a5l7_context_dispatch_part2

end ProofLab.Erdos1011N41
