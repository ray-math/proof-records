import ProofLab.Erdos1011N41S10A5L5R127J101T3Leaves125
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree104
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree113
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree118
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree121
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree62
import ProofLab.Erdos1011N41S10A5L5R127J101T3Tree81

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node976 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 3)
    (hpath3 : 1 ≤ x 57)
    (hpath4 : 1 ≤ x 58)
    (hpath5 : 1 ≤ x 59)
    (hpath6 : 1 ≤ x 47)
    : False := by
  by_cases hsplit : x 613 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node974 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 613 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node975 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node977 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 3)
    (hpath3 : 1 ≤ x 57)
    (hpath4 : 1 ≤ x 58)
    (hpath5 : 1 ≤ x 59)
    : False := by
  by_cases hsplit : x 47 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node971 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 47 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node976 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node978 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 3)
    (hpath3 : 1 ≤ x 57)
    (hpath4 : 1 ≤ x 58)
    : False := by
  by_cases hsplit : x 59 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node948 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 59 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node977 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node979 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 3)
    (hpath3 : 1 ≤ x 57)
    : False := by
  by_cases hsplit : x 58 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node909 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 58 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node978 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node980 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    (hpath2 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 57 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node832 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 57 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node979 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node981 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    (hpath1 : 1 ≤ x 14)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node655 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node980 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node982 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 68 ≤ 0)
    : False := by
  by_cases hsplit : x 14 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R127J101t3_node498 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 14 := by omega
    exact erdos1011_lp_n41_s10a5l5_R127J101t3_node981 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_node983 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 68)
    (hpath1 : x 3 ≤ 0)
    (hpath2 : x 57 ≤ 0)
    (hpath3 : x 14 ≤ 0)
    (hpath4 : x 613 ≤ 0)
    (hpath5 : x 628 ≤ 0)
    (hpath6 : x 756 ≤ 0)
    (hpath7 : x 884 ≤ 0)
    (hpath8 : x 804 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s10a5l5_R127J101t3_leaf250 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8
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


end ProofLab.Erdos1011N41
