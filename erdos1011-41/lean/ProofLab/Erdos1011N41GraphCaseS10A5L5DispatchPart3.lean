import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchBase
import ProofLab.Erdos1011N41S10A5L5R255J101T3Assembly
import ProofLab.Erdos1011N41S10A5L5R255J101T4Assembly
import ProofLab.Erdos1011N41S10A5L5R255J101T5Assembly
import ProofLab.Erdos1011N41S10A5L5R255J101T6Assembly
import ProofLab.Erdos1011N41S10A5L5R495J101T2Assembly
import ProofLab.Erdos1011N41S10A5L5R495J101T3Assembly
import ProofLab.Erdos1011N41S10A5L5R509J101T2Assembly
import ProofLab.Erdos1011N41S10A5L5R509J101T3Assembly
import ProofLab.Erdos1011N41S10A5L5R255J225T2Assembly
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R255J225T3
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R255J225T4
import ProofLab.Erdos1011N41S10A5L5R255J225T5Assembly
import ProofLab.Erdos1011N41S10A5L5R255J225T6Assembly
import ProofLab.Erdos1011N41S10A5L5R495J225T2Assembly
import ProofLab.Erdos1011N41S10A5L5R253J229T2Assembly
import ProofLab.Erdos1011N41S10A5L5R253J229T3Assembly
import ProofLab.Erdos1011N41S10A5L5R253J229T4Assembly
import ProofLab.Erdos1011N41S10A5L5R253J229T5Assembly
import ProofLab.Erdos1011N41S10A5L5R255J229T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l5_context_dispatch_part3Types : List (Nat × Nat × Nat) := [(255, 101, 3), (255, 101, 4), (255, 101, 5), (255, 101, 6), (495, 101, 2), (495, 101, 3), (509, 101, 2), (509, 101, 3), (255, 225, 2), (255, 225, 3), (255, 225, 4), (255, 225, 5), (255, 225, 6), (495, 225, 2), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (255, 229, 2), (255, 229, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch_part3 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l5_context_dispatch_part3Types) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a5l5_context_dispatch_part3Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R509J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R255J225t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R255J225t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J225t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J225t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R495J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J229t5_infeasible
  · subst p
    exact Or.inr (Or.inl rfl)
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J229t3_infeasible
#print axioms erdos1011_n41_s10a5l5_context_dispatch_part3

end ProofLab.Erdos1011N41
