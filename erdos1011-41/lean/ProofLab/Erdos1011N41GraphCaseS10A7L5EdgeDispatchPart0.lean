import ProofLab.Erdos1011N41GraphCaseS10A7L5EdgeDispatchBase
import ProofLab.Erdos1011N41S10A7L5EdgeR63J37T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR125J101T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR125J101T3Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T3Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T4Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T5Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T6Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T7Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T8Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR239J101T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T3Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J101T4Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR239J229T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T2Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T3Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T4Assembly
import ProofLab.Erdos1011N41S10A7L5EdgeR253J229T5Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a7l5edge_context_dispatch_part0Types : List (Nat × Nat × Nat) := [(63, 37, 2), (125, 101, 2), (125, 101, 3), (127, 101, 2), (127, 101, 3), (127, 101, 4), (127, 101, 5), (127, 101, 6), (127, 101, 7), (127, 101, 8), (239, 101, 2), (253, 101, 2), (253, 101, 3), (253, 101, 4), (239, 229, 2), (253, 229, 2), (253, 229, 3), (253, 229, 4), (253, 229, 5), (255, 229, 2)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a7l5edge_context_dispatch_part0 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a7l5edge_context_dispatch_part0Types) : erdos1011_n41_s10a7l5edge_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A7L5EdgeClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2)
  simp only [erdos1011_n41_s10a7l5edge_context_dispatch_part0Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R63J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R125J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R125J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t7_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R127J101t8_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R239J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J101t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J101t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J101t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R239J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a7l5edge_R253J229t5_infeasible
  · subst p
    exact Or.inr (rfl)
#print axioms erdos1011_n41_s10a7l5edge_context_dispatch_part0

end ProofLab.Erdos1011N41
