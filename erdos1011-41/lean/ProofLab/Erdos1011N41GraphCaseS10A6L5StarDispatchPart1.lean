import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchBase
import ProofLab.Erdos1011N41S10A6L5StarR125J101T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J101T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J101T6Assembly
import ProofLab.Erdos1011N41S10A6L5StarR237J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T6Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T7Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T8Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T9Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T10Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J101T11Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J101T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J101T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J101T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR239J101T6Assembly
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l5star_context_dispatch_part1Types : List (Nat × Nat × Nat) := [(125, 101, 4), (125, 101, 5), (125, 101, 6), (237, 101, 2), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (127, 101, 8), (127, 101, 9), (127, 101, 10), (127, 101, 11), (239, 101, 2), (239, 101, 3), (239, 101, 4), (239, 101, 5), (239, 101, 6), (253, 101, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch_part1 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l5star_context_dispatch_part1Types) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L5StarClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a6l5star_context_dispatch_part1Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R237J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t9_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t10_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J101t11_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R239J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R253J101t2_infeasible
#print axioms erdos1011_n41_s10a6l5star_context_dispatch_part1

end ProofLab.Erdos1011N41
