import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchBase
import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T6Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T7Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T8Assembly
import ProofLab.Erdos1011N41S10A6L5StarR493J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR493J101T3Assembly
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R239J225T2
import ProofLab.Erdos1011N41ReplayS10L5A6E19X2R239J225T3
import ProofLab.Erdos1011N41S10A6L5StarR239J225T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J225T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR247J225T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR247J225T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J101T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J101T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J101T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J225T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J225T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l5star_context_dispatch_part2Types : List (Nat × Nat × Nat) := [(253, 101, 3), (253, 101, 4), (253, 101, 5), (253, 101, 6), (253, 101, 7), (253, 101, 8), (493, 101, 2), (493, 101, 3), (239, 225, 2), (239, 225, 3), (239, 225, 4), (239, 225, 5), (247, 225, 2), (247, 225, 3), (255, 101, 2), (255, 101, 3), (255, 101, 4), (255, 101, 5), (255, 225, 2), (255, 225, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch_part2 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l5star_context_dispatch_part2Types) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L5StarClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a6l5star_context_dispatch_part2Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R493J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R493J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R239J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a6e19x2_R239J225t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J225t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J225t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R247J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R247J225t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J225t3_infeasible
#print axioms erdos1011_n41_s10a6l5star_context_dispatch_part2

end ProofLab.Erdos1011N41
