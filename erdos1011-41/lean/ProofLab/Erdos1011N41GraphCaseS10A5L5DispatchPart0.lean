import ProofLab.Erdos1011N41GraphCaseS10A5L5DispatchBase
import ProofLab.Erdos1011N41S10A5L5R63J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R63J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R63J37T4Assembly
import ProofLab.Erdos1011N41S10A5L5R111J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R111J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R125J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R125J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R125J37T4Assembly
import ProofLab.Erdos1011N41S10A5L5R237J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R237J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R111J97T2Assembly
import ProofLab.Erdos1011N41S10A5L5R111J97T3Assembly
import ProofLab.Erdos1011N41S10A5L5R127J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R127J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R127J37T4Assembly
import ProofLab.Erdos1011N41S10A5L5R127J37T5Assembly
import ProofLab.Erdos1011N41S10A5L5R239J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R239J37T3Assembly
import ProofLab.Erdos1011N41S10A5L5R253J37T2Assembly
import ProofLab.Erdos1011N41S10A5L5R253J37T3Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a5l5_context_dispatch_part0Types : List (Nat × Nat × Nat) := [(63, 37, 2), (63, 37, 3), (63, 37, 4), (111, 37, 2), (111, 37, 3), (125, 37, 2), (125, 37, 3), (125, 37, 4), (237, 37, 2), (237, 37, 3), (111, 97, 2), (111, 97, 3), (127, 37, 2), (127, 37, 3), (127, 37, 4), (127, 37, 5), (239, 37, 2), (239, 37, 3), (253, 37, 2), (253, 37, 3)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a5l5_context_dispatch_part0 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a5l5_context_dispatch_part0Types) : erdos1011_n41_s10a5l5_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A5L5Closed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a5l5_context_dispatch_part0Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R63J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R63J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R63J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R111J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R111J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R125J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R125J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R125J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R237J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R237J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R111J97t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R111J97t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R127J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R127J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R127J37t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R127J37t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R239J37t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J37t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a5l5_R253J37t3_infeasible
#print axioms erdos1011_n41_s10a5l5_context_dispatch_part0

end ProofLab.Erdos1011N41
