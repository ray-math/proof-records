import ProofLab.Erdos1011N41S9A5L7R247J149T3Leaves0
import ProofLab.Erdos1011N41S9A5L7R247J149T3Leaves1
import ProofLab.Erdos1011N41S9A5L7R247J149T3Tree1
import ProofLab.Erdos1011N41S9A5L7R247J149T3Tree2
import ProofLab.Erdos1011N41S9A5L7R247J149T3Tree3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 292)
    (hpath4 : x 357 ≤ 0)
    (hpath5 : 1 ≤ x 360)
    : False := by
  apply erdos1011_lp_n41_s9a5l7_R247J149t3_leaf2 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5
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

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 292)
    (hpath4 : x 357 ≤ 0)
    : False := by
  by_cases hsplit : x 360 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node31 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 360 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node32 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 292)
    (hpath4 : 1 ≤ x 357)
    : False := by
  apply erdos1011_lp_n41_s9a5l7_R247J149t3_leaf1 x ?_ hbounds ?_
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
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 292)
    : False := by
  by_cases hsplit : x 357 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node33 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hsplit
  · have hr : 1 ≤ x 357 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node34 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    (hpath2 : 1 ≤ x 264)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node35 x hrows hbounds hidx hpath0 hpath1 hpath2 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    (hpath1 : 1 ≤ x 296)
    : False := by
  by_cases hsplit : x 264 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node23 x hrows hbounds hidx hpath0 hpath1 hsplit
  · have hr : 1 ≤ x 264 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node36 x hrows hbounds hidx hpath0 hpath1 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : x 420 ≤ 0)
    : False := by
  by_cases hsplit : x 296 ≤ 0
  · exact erdos1011_lp_n41_s9a5l7_R247J149t3_node12 x hrows hbounds hidx hpath0 hsplit
  · have hr : 1 ≤ x 296 := by omega
    exact erdos1011_lp_n41_s9a5l7_R247J149t3_node37 x hrows hbounds hidx hpath0 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_node39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 420)
    : False := by
  apply erdos1011_lp_n41_s9a5l7_R247J149t3_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hrows r hbase
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0
    · exact hidx r hbase p hp
    · subst r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst p
      decide


end ProofLab.Erdos1011N41
