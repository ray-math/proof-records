import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchBase
import ProofLab.Erdos1011N41S10A5L7R247J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R191J133T2Assembly
import ProofLab.Erdos1011N41S10A5L7R191J133T3Assembly
import ProofLab.Erdos1011N41S10A5L7R223J133T2Assembly
import ProofLab.Erdos1011N41S10A5L7R253J133T2Assembly
import ProofLab.Erdos1011N41S10A5L7R253J133T3Assembly
import ProofLab.Erdos1011N41S10A5L7R191J137T2Assembly
import ProofLab.Erdos1011N41S10A5L7R191J137T3Assembly
import ProofLab.Erdos1011N41S10A5L7R251J137T2Assembly
import ProofLab.Erdos1011N41S10A5L7R251J137T3Assembly
import ProofLab.Erdos1011N41S10A5L7R245J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R245J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R245J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R191J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R191J149T3Assembly
import ProofLab.Erdos1011N41S10A5L7R191J149T4Assembly
import ProofLab.Erdos1011N41S10A5L7R191J149T5Assembly
import ProofLab.Erdos1011N41S10A5L7R191J149T6Assembly
import ProofLab.Erdos1011N41S10A5L7R247J149T2Assembly
import ProofLab.Erdos1011N41S10A5L7R247J149T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l7_context_dispatch_part1Types : List (Nat × Nat × Nat) := [(247, 21, 3), (191, 133, 2), (191, 133, 3), (223, 133, 2), (253, 133, 2), (253, 133, 3), (191, 137, 2), (191, 137, 3), (251, 137, 2), (251, 137, 3), (245, 149, 2), (245, 149, 3), (245, 149, 4), (191, 149, 2), (191, 149, 3), (191, 149, 4), (191, 149, 5), (191, 149, 6), (247, 149, 2), (247, 149, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch_part1 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l7_context_dispatch_part1Types) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L7Closed p.1 p.2.1 p.2.2 ∨ p = (503,405,2) ∨ p = (1013,405,2)
  simp only [erdos1011_n41_s10a5l7_context_dispatch_part1Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J133t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R223J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R253J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R253J133t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J137t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J137t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R251J137t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R251J137t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R245J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R245J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R245J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J149t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J149t3_infeasible
#print axioms erdos1011_n41_s10a5l7_context_dispatch_part1

end ProofLab.Erdos1011N41
