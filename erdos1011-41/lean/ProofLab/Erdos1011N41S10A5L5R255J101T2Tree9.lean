import ProofLab.Erdos1011N41S10A5L5R255J101T2Leaves4
import ProofLab.Erdos1011N41S10A5L5R255J101T2Tree6
import ProofLab.Erdos1011N41S10A5L5R255J101T2Tree7
import ProofLab.Erdos1011N41S10A5L5R255J101T2Tree8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 628)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 932)
    (hpath5 : 1 ≤ x 644)
    (hpath6 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 47 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node70 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 47 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node71 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 628)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 932)
    (hpath5 : 1 ≤ x 644)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node69 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node72 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 628)
    (hpath3 : 1 ≤ x 613)
    (hpath4 : 1 ≤ x 932)
    : False := by
  by_cases hsplit : x 644 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node68 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 644 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node73 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 628)
    (hpath3 : 1 ≤ x 613)
    : False := by
  by_cases hsplit : x 932 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node67 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 932 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node74 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    (hpath2 : 1 ≤ x 628)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node66 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node75 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    (hpath1 : 1 ≤ x 616)
    : False := by
  by_cases hsplit : x 628 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node63 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 628 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node76 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 998 ≤ 0)
    : False := by
  by_cases hsplit : x 616 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t2_node48 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 616 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t2_node77 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_node79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 998)
    (hpath1 : x 886 ≤ 0)
    (hpath2 : x 740 ≤ 0)
    (hpath3 : x 742 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R255J101t2_leaf8 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
    · exact hrows r hbase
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
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3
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


end ProofLab.Erdos1011N41
