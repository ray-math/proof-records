import ProofLab.Erdos1011N41GraphCaseS10A5L7DispatchBase
import ProofLab.Erdos1011N41S10A5L7R63J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R63J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R119J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R119J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R119J21T4Assembly
import ProofLab.Erdos1011N41S10A5L7R183J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R215J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R215J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R245J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R189J133T2Assembly
import ProofLab.Erdos1011N41S10A5L7R189J133T3Assembly
import ProofLab.Erdos1011N41S10A5L7R175J137T2Assembly
import ProofLab.Erdos1011N41S10A5L7R175J137T3Assembly
import ProofLab.Erdos1011N41S10A5L7R127J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R127J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R127J21T4Assembly
import ProofLab.Erdos1011N41S10A5L7R127J21T5Assembly
import ProofLab.Erdos1011N41S10A5L7R191J21T2Assembly
import ProofLab.Erdos1011N41S10A5L7R191J21T3Assembly
import ProofLab.Erdos1011N41S10A5L7R247J21T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l7_context_dispatch_part0Types : List (Nat × Nat × Nat) := [(63, 21, 2), (63, 21, 3), (119, 21, 2), (119, 21, 3), (119, 21, 4), (183, 21, 2), (215, 21, 2), (215, 21, 3), (245, 21, 2), (189, 133, 2), (189, 133, 3), (175, 137, 2), (175, 137, 3), (127, 21, 2), (127, 21, 3), (127, 21, 4), (127, 21, 5), (191, 21, 2), (191, 21, 3), (247, 21, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l7_context_dispatch_part0 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l7_context_dispatch_part0Types) : erdos1011_n41_s10a5l7_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L7Closed p.1 p.2.1 p.2.2 ∨ p = (503,405,2) ∨ p = (1013,405,2)
  simp only [erdos1011_n41_s10a5l7_context_dispatch_part0Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R63J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R63J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R119J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R119J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R119J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R183J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R215J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R215J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R245J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R189J133t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R189J133t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R175J137t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R175J137t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R127J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R127J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R127J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R127J21t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R191J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l7_R247J21t2_infeasible
#print axioms erdos1011_n41_s10a5l7_context_dispatch_part0

end ProofLab.Erdos1011N41
