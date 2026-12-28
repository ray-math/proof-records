import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Leaves0
import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Tree1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    (hpath11 : 1 ≤ x 820)
    (hpath12 : 1 ≤ x 844)
    (hpath13 : 1 ≤ x 852)
    (hpath14 : 1 ≤ x 632)
    (hpath15 : 1 ≤ x 740)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R239J229t2_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    (hpath11 : 1 ≤ x 820)
    (hpath12 : 1 ≤ x 844)
    (hpath13 : 1 ≤ x 852)
    (hpath14 : 1 ≤ x 632)
    : False := by
  by_cases hsplit : x 740 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 740 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    (hpath11 : 1 ≤ x 820)
    (hpath12 : 1 ≤ x 844)
    (hpath13 : 1 ≤ x 852)
    : False := by
  by_cases hsplit : x 632 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 632 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    (hpath11 : 1 ≤ x 820)
    (hpath12 : 1 ≤ x 844)
    : False := by
  by_cases hsplit : x 852 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 852 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    (hpath11 : 1 ≤ x 820)
    : False := by
  by_cases hsplit : x 844 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 844 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    (hpath10 : 1 ≤ x 812)
    : False := by
  by_cases hsplit : x 820 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 820 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 788)
    : False := by
  by_cases hsplit : x 812 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 812 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_node23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 684)
    (hpath3 : 1 ≤ x 692)
    (hpath4 : 1 ≤ x 716)
    (hpath5 : 1 ≤ x 724)
    (hpath6 : 1 ≤ x 748)
    (hpath7 : 1 ≤ x 756)
    (hpath8 : 1 ≤ x 780)
    : False := by
  by_cases hsplit : x 788 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 788 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R239J229t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
