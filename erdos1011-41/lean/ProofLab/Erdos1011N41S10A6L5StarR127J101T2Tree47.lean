import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Leaves388
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Leaves389
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree45
import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Tree46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node376 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : x 652 ≤ 0)
    (hpath13 : 1 ≤ x 654)
    (hpath14 : 1 ≤ x 750)
    (hpath15 : 1 ≤ x 758)
    (hpath16 : 1 ≤ x 772)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf778 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16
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
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node377 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : x 652 ≤ 0)
    (hpath13 : 1 ≤ x 654)
    (hpath14 : 1 ≤ x 750)
    (hpath15 : 1 ≤ x 758)
    : False := by
  by_cases hsplit : x 772 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node375 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 772 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node376 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node378 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : x 652 ≤ 0)
    (hpath13 : 1 ≤ x 654)
    (hpath14 : 1 ≤ x 750)
    : False := by
  by_cases hsplit : x 758 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node364 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 758 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node377 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node379 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : x 652 ≤ 0)
    (hpath13 : 1 ≤ x 654)
    : False := by
  by_cases hsplit : x 750 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node363 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 750 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node378 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node380 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : x 652 ≤ 0)
    : False := by
  by_cases hsplit : x 654 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node362 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 654 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node379 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node381 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    (hpath12 : 1 ≤ x 652)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf777 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12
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
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node382 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 870)
    : False := by
  by_cases hsplit : x 652 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node380 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 652 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node381 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_node383 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 676 ≤ 0)
    (hpath1 : x 677 ≤ 0)
    (hpath2 : x 680 ≤ 0)
    (hpath3 : x 648 ≤ 0)
    (hpath4 : x 740 ≤ 0)
    (hpath5 : x 741 ≤ 0)
    (hpath6 : 1 ≤ x 742)
    (hpath7 : x 744 ≤ 0)
    (hpath8 : x 760 ≤ 0)
    (hpath9 : 1 ≤ x 660)
    (hpath10 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 870 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node361 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 870 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t2_node382 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr


end ProofLab.Erdos1011N41
