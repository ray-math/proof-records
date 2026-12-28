import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchBase
import ProofLab.Erdos1011N41S10A5L5R255J229T4Assembly
import ProofLab.Erdos1011N41S10A5L5R255J229T5Assembly
import ProofLab.Erdos1011N41S10A5L5R255J229T6Assembly
import ProofLab.Erdos1011N41S10A5L5R255J229T7Assembly
import ProofLab.Erdos1011N41S10A5L5R495J229T2Assembly
import ProofLab.Erdos1011N41S10A5L5R495J229T3Assembly
import ProofLab.Erdos1011N41S10A5L5R495J229T4Assembly
import ProofLab.Erdos1011N41S10A5L5R509J229T3Assembly
import ProofLab.Erdos1011N41S10A5L5R509J229T4Assembly
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R509J229T5
import ProofLab.Erdos1011N41S10A5L5R509J229T6Assembly
import ProofLab.Erdos1011N41S10A5L5R509J229T7Assembly
import ProofLab.Erdos1011N41S10A5L5R1005J229T2Assembly
import ProofLab.Erdos1011N41S10A5L5R511J229T2Assembly
import ProofLab.Erdos1011N41S10A5L5R511J229T3Assembly
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R511J229T4
import ProofLab.Erdos1011N41S10A5L5R511J229T5Assembly
import ProofLab.Erdos1011N41S10A5L5R511J229T6Assembly
import ProofLab.Erdos1011N41S10A5L5R1021J229T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l5_context_dispatch_part4Types : List (Nat × Nat × Nat) := [(255, 229, 4), (255, 229, 5), (255, 229, 6), (255, 229, 7), (495, 229, 2), (495, 229, 3), (495, 229, 4), (509, 229, 2), (509, 229, 3), (509, 229, 4), (509, 229, 5), (509, 229, 6), (509, 229, 7), (1005, 229, 2), (511, 229, 2), (511, 229, 3), (511, 229, 4), (511, 229, 5), (511, 229, 6), (1021, 229, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch_part4 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l5_context_dispatch_part4Types) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a5l5_context_dispatch_part4Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J229t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J229t4_infeasible
  · subst p
    exact Or.inr (Or.inr (rfl))
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R509J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J229t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R1005J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R511J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R511J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R511J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R511J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R511J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R1021J229t2_infeasible
#print axioms erdos1011_n41_s10a5l5_context_dispatch_part4

end ProofLab.Erdos1011N41
