import ProofLab.Erdos1011N41GraphCaseS10A6L5StarDispatchBase
import ProofLab.Erdos1011N41S10A6L5StarR255J229T9Assembly
import ProofLab.Erdos1011N41S10A6L5StarR255J229T10Assembly
import ProofLab.Erdos1011N41S10A6L5StarR495J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR495J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR495J229T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR509J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR509J229T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR509J229T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR509J229T6Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J229T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J229T4Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J229T5Assembly
import ProofLab.Erdos1011N41S10A6L5StarR1021J229T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J485T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR511J485T3Assembly
import ProofLab.Erdos1011N41S10A6L5StarR1021J485T2Assembly
import ProofLab.Erdos1011N41S10A6L5StarR1023J485T1Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l5star_context_dispatch_part4Types : List (Nat × Nat × Nat) := [(255, 229, 9), (255, 229, 10), (495, 229, 2), (495, 229, 3), (495, 229, 4), (509, 229, 2), (509, 229, 3), (509, 229, 4), (509, 229, 5), (509, 229, 6), (511, 229, 2), (511, 229, 3), (511, 229, 4), (511, 229, 5), (1021, 229, 2), (511, 485, 2), (511, 485, 3), (1021, 485, 2), (1023, 485, 1)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l5star_context_dispatch_part4 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l5star_context_dispatch_part4Types) : erdos1011_n41_s10a6l5star_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L5StarClosed p.1 p.2.1 p.2.2 ∨ p = (255,229,2) ∨ p = (509,229,2)
  simp only [erdos1011_n41_s10a6l5star_context_dispatch_part4Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t9_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R255J229t10_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R495J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R495J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R495J229t4_infeasible
  · subst p
    exact Or.inr (Or.inr (rfl))
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R509J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R509J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R509J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R509J229t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J229t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J229t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J229t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R1021J229t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J485t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R511J485t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R1021J485t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l5star_R1023J485t1_infeasible
#print axioms erdos1011_n41_s10a6l5star_context_dispatch_part4

end ProofLab.Erdos1011N41
