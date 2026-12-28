import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchBase
import ProofLab.Erdos1011N41S10A6L5StarR255J225T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J225T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J229T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J229T4Assembly
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R253J229T5
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R253J229T6
import ProofLab.Erdos1011N41S10A6L5StarR253J229T7Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J229T8Assembly
import ProofLab.Erdos1011N41S10A6L5StarR493J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J229T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J229T6Assembly
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R255J229T7
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R255J229T8
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l5star_context_dispatch_part3Types : List (Nat × Nat × Nat) := [(255, 225, 4), (255, 225, 5), (239, 229, 2), (239, 229, 3), (239, 229, 4), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (253, 229, 6), (253, 229, 7), (253, 229, 8), (493, 229, 2), (255, 229, 2), (255, 229, 3), (255, 229, 4), (255, 229, 5), (255, 229, 6), (255, 229, 7), (255, 229, 8)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch_part3 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l5star_context_dispatch_part3Types) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L5StarClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a6l5star_context_dispatch_part3Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J225t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J225t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R253J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R253J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J229t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J229t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R493J229t2_infeasible
  · subst p
    exact Or.inr (Or.inl rfl)
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R255J229t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R255J229t8_infeasible
#print axioms erdos1011_n41_s10a6l5star_context_dispatch_part3

end ProofLab.Erdos1011N41
