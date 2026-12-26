import ProofLab.Erdos1011ActualRichBranchCompact
import ProofLab.Erdos1011GraphBranches9

theorem erdos1011_nine_branch_43 :
    Erdos1011.Five.ResidualBranchBound 43 9 := by
  apply erdos1011_branchBound_of_actual_rich_of_hemax (q := 57) (hemax := 20) (by decide)
  · intro H u v _ hH _ hs
    have h := Erdos1011.kernel_residual_edge_bound_of_triangle_free_card hH.1.1 hs
    exact h
  · intro H u v hH huv hD hA hB hs _
    obtain ⟨ell,hlo,hhi,hodd,f,hr,hcycle⟩ := Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
    obtain ⟨a,ha⟩ := hodd
    have hell : ell = 5 ∨ ell = 7 ∨ ell = 9 := by omega
    refine ⟨f,hr,fun A B hAi hBi hcomp hcovA hcovB hrichA hrichB _ => ?_⟩
    exact erdos1011_nine_labelled_le_57 hell
      (hH.1.1.comap (SimpleGraph.Embedding.comap f H).isContained)
      (fun x y h => hcycle h) hAi hBi hcomp hcovA hcovB hrichA hrichB

#print axioms erdos1011_nine_branch_43

theorem erdos1011_nine_branch_42 :
    Erdos1011.Five.ResidualBranchBound 42 9 := by
  apply erdos1011_branchBound_of_actual_rich_of_hemax (q := 57) (hemax := 20) (by decide)
  · intro H u v _ hH _ hs
    have h := Erdos1011.kernel_residual_edge_bound_of_triangle_free_card hH.1.1 hs
    exact h
  · intro H u v hH huv hD hA hB hs _
    obtain ⟨ell,hlo,hhi,hodd,f,hr,hcycle⟩ := Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
    obtain ⟨a,ha⟩ := hodd
    have hell : ell = 5 ∨ ell = 7 ∨ ell = 9 := by omega
    refine ⟨f,hr,fun A B hAi hBi hcomp hcovA hcovB hrichA hrichB _ => ?_⟩
    exact erdos1011_nine_labelled_le_57 hell
      (hH.1.1.comap (SimpleGraph.Embedding.comap f H).isContained)
      (fun x y h => hcycle h) hAi hBi hcomp hcovA hcovB hrichA hrichB

#print axioms erdos1011_nine_branch_42
