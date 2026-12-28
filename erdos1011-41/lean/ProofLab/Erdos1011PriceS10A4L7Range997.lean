import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range997Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range997Table : List Erdos1011PriceWitness := [
  ⟨997, 1, 6, 4, 40⟩,
  ⟨997, 4, 6, 2, 40⟩,
  ⟨997, 5, 4, 4, 68⟩,
  ⟨997, 32, 6, 4, 42⟩,
  ⟨997, 33, 4, 4, 68⟩,
  ⟨997, 36, 4, 4, 66⟩,
  ⟨997, 37, 4, 6, 82⟩,
  ⟨997, 64, 6, 6, 42⟩,
  ⟨997, 68, 4, 6, 66⟩,
  ⟨997, 128, 6, 6, 42⟩,
  ⟨997, 129, 4, 6, 66⟩,
  ⟨997, 132, 4, 6, 66⟩,
  ⟨997, 133, 4, 6, 82⟩,
  ⟨997, 160, 4, 6, 66⟩,
  ⟨997, 161, 4, 6, 82⟩,
  ⟨997, 164, 4, 6, 80⟩,
  ⟨997, 165, 4, 6, 92⟩,
  ⟨997, 192, 4, 6, 66⟩,
  ⟨997, 196, 4, 6, 82⟩,
  ⟨997, 256, 6, 6, 42⟩,
  ⟨997, 257, 4, 6, 66⟩,
  ⟨997, 260, 4, 6, 66⟩,
  ⟨997, 261, 4, 6, 82⟩,
  ⟨997, 288, 4, 6, 66⟩,
  ⟨997, 289, 4, 6, 82⟩,
  ⟨997, 292, 4, 6, 80⟩,
  ⟨997, 293, 4, 6, 92⟩,
  ⟨997, 320, 4, 6, 66⟩,
  ⟨997, 324, 4, 6, 82⟩,
  ⟨997, 384, 4, 6, 66⟩,
  ⟨997, 385, 4, 8, 82⟩,
  ⟨997, 388, 4, 6, 82⟩,
  ⟨997, 389, 4, 8, 90⟩,
  ⟨997, 416, 4, 8, 80⟩,
  ⟨997, 417, 4, 8, 88⟩,
  ⟨997, 420, 4, 8, 88⟩,
  ⟨997, 448, 4, 8, 78⟩,
  ⟨997, 452, 3, 8, 86⟩,
  ⟨997, 512, 6, 6, 42⟩,
  ⟨997, 513, 4, 6, 66⟩,
  ⟨997, 516, 4, 6, 66⟩,
  ⟨997, 517, 4, 6, 82⟩,
  ⟨997, 544, 4, 6, 66⟩,
  ⟨997, 545, 4, 6, 82⟩,
  ⟨997, 548, 4, 6, 80⟩,
  ⟨997, 549, 4, 6, 92⟩,
  ⟨997, 576, 4, 6, 66⟩,
  ⟨997, 580, 4, 6, 82⟩,
  ⟨997, 640, 4, 6, 66⟩,
  ⟨997, 641, 4, 8, 82⟩,
  ⟨997, 644, 4, 6, 82⟩,
  ⟨997, 645, 4, 8, 90⟩,
  ⟨997, 672, 4, 8, 80⟩,
  ⟨997, 673, 4, 8, 88⟩,
  ⟨997, 676, 4, 8, 88⟩,
  ⟨997, 704, 4, 8, 78⟩,
  ⟨997, 708, 3, 8, 86⟩,
  ⟨997, 768, 4, 6, 66⟩,
  ⟨997, 769, 4, 8, 82⟩,
  ⟨997, 772, 4, 6, 82⟩,
  ⟨997, 773, 4, 8, 90⟩,
  ⟨997, 800, 4, 8, 80⟩,
  ⟨997, 801, 4, 8, 88⟩,
  ⟨997, 804, 4, 8, 88⟩,
  ⟨997, 832, 4, 8, 78⟩,
  ⟨997, 836, 3, 8, 86⟩,
  ⟨997, 896, 3, 8, 77⟩,
  ⟨997, 897, 2, 8, 82⟩,
  ⟨997, 900, 2, 8, 84⟩,
  ⟨997, 928, 2, 8, 80⟩,
  ⟨997, 960, 2, 8, 74⟩]

theorem erdos1011PriceS10A4L7Range997Keys : erdos1011PriceS10A4L7Range997Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range997Domain 997 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range997Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range997Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range997 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range997Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range997Keys erdos1011PriceS10A4L7Range997Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range997
