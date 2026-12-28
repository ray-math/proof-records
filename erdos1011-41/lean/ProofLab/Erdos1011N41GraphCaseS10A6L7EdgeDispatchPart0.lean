import ProofLab.Erdos1011N41GraphCaseS10A6L7EdgeDispatchBase
import ProofLab.Erdos1011N41S10A6L7EdgeR63J21T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR63J21T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR119J21T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR119J21T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR215J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR245J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR245J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T5Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T6Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T2Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T4Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T5Assembly
import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T6Assembly
namespace ProofLab.Erdos1011N41
def erdos1011_n41_s10a6l7edge_context_dispatch_part0Types : List (Nat × Nat × Nat) := [(63, 21, 2), (63, 21, 3), (119, 21, 2), (119, 21, 3), (127, 21, 2), (127, 21, 3), (127, 21, 4), (215, 149, 2), (245, 149, 2), (245, 149, 3), (191, 149, 2), (191, 149, 3), (191, 149, 4), (191, 149, 5), (191, 149, 6), (247, 149, 2), (247, 149, 3), (247, 149, 4), (247, 149, 5), (247, 149, 6)]

set_option maxRecDepth 65536 in
theorem erdos1011_n41_s10a6l7edge_context_dispatch_part0 (p : Nat × Nat × Nat) (h : p ∈ erdos1011_n41_s10a6l7edge_context_dispatch_part0Types) : erdos1011_n41_s10a6l7edge_context_dispatch_result p := by
  change erdos1011OrdinaryN41S10A6L7EdgeClosed p.1 p.2.1 p.2.2 ∨ p = (503,405,2)
  simp only [erdos1011_n41_s10a6l7edge_context_dispatch_part0Types,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R63J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R63J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R119J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R119J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R127J21t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R127J21t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R127J21t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R215J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R245J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R245J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R191J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R191J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R191J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R191J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R191J149t6_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t2_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t3_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t4_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t5_infeasible
  · subst p
    exact Or.inl erdos1011_lp_n41_s10a6l7edge_R247J149t6_infeasible
#print axioms erdos1011_n41_s10a6l7edge_context_dispatch_part0

end ProofLab.Erdos1011N41
