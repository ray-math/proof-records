import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Leaves5
import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Tree0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    (hpath8 : 1 ≤ x 302)
    (hpath9 : 1 ≤ x 310)
    (hpath10 : 1 ≤ x 332)
    (hpath11 : x 342 ≤ 0)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf11 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    (hpath8 : 1 ≤ x 302)
    (hpath9 : 1 ≤ x 310)
    (hpath10 : 1 ≤ x 332)
    (hpath11 : 1 ≤ x 342)
    : False := by
  apply erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf10 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    (hpath8 : 1 ≤ x 302)
    (hpath9 : 1 ≤ x 310)
    (hpath10 : 1 ≤ x 332)
    : False := by
  by_cases hsplit : x 342 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node8 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 342 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node9 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    (hpath8 : 1 ≤ x 302)
    (hpath9 : 1 ≤ x 310)
    : False := by
  by_cases hsplit : x 332 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node7 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 332 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node10 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    (hpath8 : 1 ≤ x 302)
    : False := by
  by_cases hsplit : x 310 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node6 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 310 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    (hpath7 : 1 ≤ x 326)
    : False := by
  by_cases hsplit : x 302 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node5 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 302 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    (hpath6 : 1 ≤ x 300)
    : False := by
  by_cases hsplit : x 326 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node4 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 326 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_node15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 357 ≤ 0)
    (hpath1 : x 360 ≤ 0)
    (hpath2 : x 344 ≤ 0)
    (hpath3 : 1 ≤ x 301)
    (hpath4 : 1 ≤ x 294)
    (hpath5 : 1 ≤ x 365)
    : False := by
  by_cases hsplit : x 300 ≤ 0
  · exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node3 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 300 := by omega
    exact erdos1011_lp_n41_s9a6l5edge_R255J229t2_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr


end ProofLab.Erdos1011N41
