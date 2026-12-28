import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchBase
import ProofLab.Erdos1011N41S10A5L5R239J101T4Assembly
import ProofLab.Erdos1011N41S10A5L5R239J101T5Assembly
import ProofLab.Erdos1011N41S10A5L5R239J101T6Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T2Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T3Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T4Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T5Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T6Assembly
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R253J101T7
import ProofLab.Erdos1011N41S10A5L5R253J101T8Assembly
import ProofLab.Erdos1011N41S10A5L5R253J101T9Assembly
import ProofLab.Erdos1011N41S10A5L5R493J101T2Assembly
import ProofLab.Erdos1011N41S10A5L5R493J101T3Assembly
import ProofLab.Erdos1011N41S10A5L5R493J101T4Assembly
import ProofLab.Erdos1011N41S10A5L5R493J101T5Assembly
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R239J225T2
import ProofLab.Erdos1011N41ReplayS10L5A5E21X0R239J225T3
import ProofLab.Erdos1011N41S10A5L5R239J225T4Assembly
import ProofLab.Erdos1011N41S10A5L5R239J225T5Assembly
import ProofLab.Erdos1011N41S10A5L5R255J101T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l5_context_dispatch_part2Types : List (Nat × Nat × Nat) := [(239, 101, 4), (239, 101, 5), (239, 101, 6), (253, 101, 2), (253, 101, 3), (253, 101, 4), (253, 101, 5), (253, 101, 6), (253, 101, 7), (253, 101, 8), (253, 101, 9), (493, 101, 2), (493, 101, 3), (493, 101, 4), (493, 101, 5), (239, 225, 2), (239, 225, 3), (239, 225, 4), (239, 225, 5), (255, 101, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch_part2 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l5_context_dispatch_part2Types) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a5l5_context_dispatch_part2Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R253J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J101t9_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R493J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R493J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R493J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R493J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_replay_s10l5a5e21x0_R239J225t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J225t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J225t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R255J101t2_infeasible
#print axioms erdos1011_n41_s10a5l5_context_dispatch_part2

end ProofLab.Erdos1011N41
