import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchBase
import ProofLab.Erdos1011N41S10A6L5StarR63J37T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR63J37T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR63J37T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR63J37T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J37T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J37T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J37T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J37T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J97T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J97T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J37T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J37T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J37T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J97T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J97T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR127J97T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR111J101T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l5star_context_dispatch_part0Types : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (63, 37, 5), (111, 37, 2), (111, 37, 3), (125, 37, 2), (125, 37, 3), (111, 97, 2), (111, 97, 3), (127, 37, 2), (127, 37, 3), (127, 37, 4), (127, 97, 2), (127, 97, 3), (127, 97, 4), (111, 101, 2), (111, 101, 3), (125, 101, 2), (125, 101, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch_part0 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l5star_context_dispatch_part0Types) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L5StarClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a6l5star_context_dispatch_part0Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R63J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R63J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R63J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R63J37t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J97t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J97t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J97t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J97t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R127J97t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R111J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R125J101t3_infeasible
#print axioms erdos1011_n41_s10a6l5star_context_dispatch_part0

end ProofLab.Erdos1011N41
