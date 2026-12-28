import ProofLab.Erdos1011N41S9A4L5R253J101T2Tree1
import ProofLab.Erdos1011N41S9A4L5R253J101T2Tree2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    (hpath8 : 1 ≤ x 292)
    (hpath9 : 1 ≤ x 388)
    (hpath10 : 1 ≤ x 261)
    (hpath11 : 1 ≤ x 265)
    : False := by
  by_cases hsplit : x 269 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node22 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hsplit
  · have hr : 1 ≤ x 269 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node23 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hpath11 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    (hpath8 : 1 ≤ x 292)
    (hpath9 : 1 ≤ x 388)
    (hpath10 : 1 ≤ x 261)
    : False := by
  by_cases hsplit : x 265 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node21 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hsplit
  · have hr : 1 ≤ x 265 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node24 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hpath10 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    (hpath8 : 1 ≤ x 292)
    (hpath9 : 1 ≤ x 388)
    : False := by
  by_cases hsplit : x 261 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node20 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hsplit
  · have hr : 1 ≤ x 261 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node25 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hpath9 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    (hpath8 : 1 ≤ x 292)
    : False := by
  by_cases hsplit : x 388 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node19 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hsplit
  · have hr : 1 ≤ x 388 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node26 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hpath8 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    (hpath7 : 1 ≤ x 278)
    : False := by
  by_cases hsplit : x 292 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node18 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hsplit
  · have hr : 1 ≤ x 292 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node27 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hpath7 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    (hpath6 : 1 ≤ x 276)
    : False := by
  by_cases hsplit : x 278 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node13 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hsplit
  · have hr : 1 ≤ x 278 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node28 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hpath6 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    (hpath5 : 1 ≤ x 270)
    : False := by
  by_cases hsplit : x 276 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node12 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hsplit
  · have hr : 1 ≤ x 276 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node29 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hpath5 hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_node31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2, ∀ p ∈ r.coeffs, p.1 < 4096)
    (hpath0 : 1 ≤ x 357)
    (hpath1 : 1 ≤ x 262)
    (hpath2 : 1 ≤ x 264)
    (hpath3 : 1 ≤ x 268)
    (hpath4 : 1 ≤ x 360)
    : False := by
  by_cases hsplit : x 270 ≤ 0
  · exact erdos1011_lp_n41_s9a4l5_R253J101t2_node11 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hsplit
  · have hr : 1 ≤ x 270 := by omega
    exact erdos1011_lp_n41_s9a4l5_R253J101t2_node30 x hrows hbounds hidx hpath0 hpath1 hpath2 hpath3 hpath4 hr


end ProofLab.Erdos1011N41
