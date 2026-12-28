import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Leaves20
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Leaves21
import ProofLab.Erdos1011N41S10A6L5StarR253J101T2Tree21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node176 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : x 676 ≤ 0)
    (hpath12 : x 630 ≤ 0)
    : False := by
  by_cases hsplit : x 870 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node174 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 870 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node175 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node177 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : x 676 ≤ 0)
    (hpath12 : 1 ≤ x 630)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf43 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : x 676 ≤ 0)
    : False := by
  by_cases hsplit : x 630 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node176 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 630 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node177 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    (hpath10 : 1 ≤ x 684)
    (hpath11 : 1 ≤ x 676)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf42 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node180 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    (hpath10 : 1 ≤ x 684)
    : False := by
  by_cases hsplit : x 676 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node178 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 676 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node179 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node181 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : x 900 ≤ 0)
    : False := by
  by_cases hsplit : x 684 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node169 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 684 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node180 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node182 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    (hpath9 : 1 ≤ x 900)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R253J101t2_leaf41 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t2_node183 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 632)
    (hpath1 : x 628 ≤ 0)
    (hpath2 : 1 ≤ x 646)
    (hpath3 : x 644 ≤ 0)
    (hpath4 : 1 ≤ x 645)
    (hpath5 : 1 ≤ x 652)
    (hpath6 : 1 ≤ x 772)
    (hpath7 : 1 ≤ x 804)
    (hpath8 : 1 ≤ x 812)
    : False := by
  by_cases hsplit : x 900 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node181 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 900 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R253J101t2_node182 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
