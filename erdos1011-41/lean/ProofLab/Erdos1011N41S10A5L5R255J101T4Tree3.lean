import ProofLab.Erdos1011N41S10A5L5R255J101T4Tree1
import ProofLab.Erdos1011N41S10A5L5R255J101T4Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    (hpath11 : 1 ≤ x 920)
    (hpath12 : 1 ≤ x 940)
    (hpath13 : 1 ≤ x 948)
    (hpath14 : 1 ≤ x 952)
    (hpath15 : 1 ≤ x 972)
    : False := by
  by_cases hsplit : x 980 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hsplit
  · have hr : 1 ≤ x 980 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hpath15 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    (hpath11 : 1 ≤ x 920)
    (hpath12 : 1 ≤ x 940)
    (hpath13 : 1 ≤ x 948)
    (hpath14 : 1 ≤ x 952)
    : False := by
  by_cases hsplit : x 972 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node17 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hsplit
  · have hr : 1 ≤ x 972 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hpath14 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    (hpath11 : 1 ≤ x 920)
    (hpath12 : 1 ≤ x 940)
    (hpath13 : 1 ≤ x 948)
    : False := by
  by_cases hsplit : x 952 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node16 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hsplit
  · have hr : 1 ≤ x 952 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hpath13 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    (hpath11 : 1 ≤ x 920)
    (hpath12 : 1 ≤ x 940)
    : False := by
  by_cases hsplit : x 948 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node15 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hsplit
  · have hr : 1 ≤ x 948 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hpath12 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    (hpath11 : 1 ≤ x 920)
    : False := by
  by_cases hsplit : x 940 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node14 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 940 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    (hpath10 : 1 ≤ x 916)
    : False := by
  by_cases hsplit : x 920 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 920 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    (hpath9 : 1 ≤ x 908)
    : False := by
  by_cases hsplit : x 916 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 916 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t4_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 4, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 652)
    (hpath1 : 1 ≤ x 660)
    (hpath2 : 1 ≤ x 664)
    (hpath3 : 1 ≤ x 684)
    (hpath4 : 1 ≤ x 692)
    (hpath5 : 1 ≤ x 696)
    (hpath6 : 1 ≤ x 716)
    (hpath7 : 1 ≤ x 724)
    (hpath8 : 1 ≤ x 728)
    : False := by
  by_cases hsplit : x 908 ≤ 0
  · exact erdos1011_lp_n41_s10a5l5_R255J101t4_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 908 := by omega
    exact erdos1011_lp_n41_s10a5l5_R255J101t4_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr


end ProofLab.Erdos1011N41
