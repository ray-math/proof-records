import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchBase
import ProofLab.Erdos1011N41S10A5L7R445J389T3Assembly
import ProofLab.Erdos1011N41S10A5L7R445J389T4Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R431J393T2
import ProofLab.Erdos1011N41S10A5L7R431J393T3Assembly
import ProofLab.Erdos1011N41S10A5L7R431J393T4Assembly
import ProofLab.Erdos1011N41S10A5L7R255J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R255J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R255J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R255J149T5Assembly
import ProofLab.Erdos1011N41S10A5L7R255J149T6Assembly
import ProofLab.Erdos1011N41S10A5L7R447J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R447J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R503J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R503J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R447J389T2Assembly
import ProofLab.Erdos1011N41S10A5L7R509J389T2Assembly
import ProofLab.Erdos1011N41S10A5L7R509J389T3Assembly
import ProofLab.Erdos1011N41S10A5L7R447J393T2Assembly
import ProofLab.Erdos1011N41S10A5L7R501J405T2Assembly
import ProofLab.Erdos1011N41ReplayS10L7A5E21X0R501J405T3
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l7_context_dispatch_part3Types : List (Nat × Nat × Nat) := [(445, 389, 3), (445, 389, 4), (431, 393, 2), (431, 393, 3), (431, 393, 4), (255, 149, 2), (255, 149, 3), (255, 149, 4), (255, 149, 5), (255, 149, 6), (447, 149, 2), (447, 149, 3), (503, 149, 2), (503, 149, 3), (447, 389, 2), (509, 389, 2), (509, 389, 3), (447, 393, 2), (501, 405, 2), (501, 405, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch_part3 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l7_context_dispatch_part3Types) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L7Closed p.1 p.2.1 p.2.2 ∨ p = (503,405,2) ∨ p = (1013,405,2)
  simp only [erdos1011_n41_s10a5l7_context_dispatch_part3Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R445J389t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R445J389t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R431J393t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R431J393t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R431J393t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R255J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R255J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R255J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R255J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R255J149t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R503J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J389t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R509J389t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R509J389t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R447J393t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R501J405t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l7a5e21x0_R501J405t3_infeasible
#print axioms erdos1011_n41_s10a5l7_context_dispatch_part3

end ProofLab.Erdos1011N41
