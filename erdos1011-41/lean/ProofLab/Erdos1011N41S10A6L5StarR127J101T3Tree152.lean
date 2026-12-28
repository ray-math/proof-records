import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Leaves0
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree120
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree148
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree149
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree150
import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Tree151

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1216 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    (hpath15 : 1 ≤ x 884)
    (hpath16 : 1 ≤ x 1012)
    (hpath17 : 1 ≤ x 15)
    (hpath18 : 1 ≤ x 3)
    (hpath19 : 1 ≤ x 7)
    : False := by
  apply erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf0 x ?_ hbounds ?_
  · intro r hr
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19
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
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
    · subst r
      simp [Erdos1011Row.Satisfies, erdos1011RowSum] <;> omega
  · intro r hr p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with hbase | hbr0 | hbr1 | hbr2 | hbr3 | hbr4 | hbr5 | hbr6 | hbr7 | hbr8 | hbr9 | hbr10 | hbr11 | hbr12 | hbr13 | hbr14 | hbr15 | hbr16 | hbr17 | hbr18 | hbr19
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
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1217 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    (hpath15 : 1 ≤ x 884)
    (hpath16 : 1 ≤ x 1012)
    (hpath17 : 1 ≤ x 15)
    (hpath18 : 1 ≤ x 3)
    : False := by
  by_cases hsplit : x 7 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1215 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hsplit
  · have hr : 1 ≤ x 7 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1216 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hpath18 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1218 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    (hpath15 : 1 ≤ x 884)
    (hpath16 : 1 ≤ x 1012)
    (hpath17 : 1 ≤ x 15)
    : False := by
  by_cases hsplit : x 3 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1206 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hsplit
  · have hr : 1 ≤ x 3 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1217 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hpath17 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1219 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    (hpath15 : 1 ≤ x 884)
    (hpath16 : 1 ≤ x 1012)
    : False := by
  by_cases hsplit : x 15 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1201 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hsplit
  · have hr : 1 ≤ x 15 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1218 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hpath16 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1220 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    (hpath15 : 1 ≤ x 884)
    : False := by
  by_cases hsplit : x 1012 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1194 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 1012 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1219 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1221 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    (hpath14 : 1 ≤ x 756)
    : False := by
  by_cases hsplit : x 884 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1193 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 884 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1220 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1222 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    (hpath13 : 1 ≤ x 916)
    : False := by
  by_cases hsplit : x 756 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1188 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 756 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1221 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_node1223 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 648)
    (hpath1 : 1 ≤ x 649)
    (hpath2 : 1 ≤ x 652)
    (hpath3 : 1 ≤ x 660)
    (hpath4 : 1 ≤ x 664)
    (hpath5 : 1 ≤ x 677)
    (hpath6 : 1 ≤ x 676)
    (hpath7 : 1 ≤ x 758)
    (hpath8 : 1 ≤ x 780)
    (hpath9 : 1 ≤ x 886)
    (hpath10 : 1 ≤ x 788)
    (hpath11 : 1 ≤ x 908)
    (hpath12 : 1 ≤ x 1014)
    : False := by
  by_cases hsplit : x 916 ≤ 0
  · exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node967 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 916 := by omega
    exact erdos1011_lp_n41_s10a6l5star_R127J101t3_node1222 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr


end ProofLab.Erdos1011N41
