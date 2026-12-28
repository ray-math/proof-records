import ProofLab.Erdos1011N41S10A5L5R63J37T3Leaves1
import ProofLab.Erdos1011N41S10A5L5R63J37T3Tree2
import ProofLab.Erdos1011N41S10A5L5R63J37T3Tree3
import ProofLab.Erdos1011N41S10A5L5R63J37T3Tree4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    (hpath6 : 1 ≤ x 632)
    (hpath7 : 1 ≤ x 677)
    (hpath8 : 1 ≤ x 741)
    (hpath9 : 1 ≤ x 805)
    : False := by
  by_cases hsplit : x 869 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 869 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node39 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    (hpath6 : 1 ≤ x 632)
    (hpath7 : 1 ≤ x 677)
    (hpath8 : 1 ≤ x 741)
    : False := by
  by_cases hsplit : x 805 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 805 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node40 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    (hpath6 : 1 ≤ x 632)
    (hpath7 : 1 ≤ x 677)
    : False := by
  by_cases hsplit : x 741 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 741 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node41 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    (hpath6 : 1 ≤ x 632)
    : False := by
  by_cases hsplit : x 677 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 677 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node42 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 632 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 632 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node43 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node44 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    (hpath4 : 1 ≤ x 740)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R63J37t3_leaf3 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R63J37t3_node47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 63 37 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 622 ≤ 0)
    (hpath1 : 1 ≤ x 630)
    (hpath2 : x 868 ≤ 0)
    (hpath3 : x 676 ≤ 0)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R63J37t3_node45 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a5l5_R63J37t3_node46 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr


end ProofLab.Erdos1011N41
