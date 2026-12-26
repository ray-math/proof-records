import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range998Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range998Table : List Erdos1011PriceWitness := [
  ⟨998, 2, 6, 4, 40⟩,
  ⟨998, 4, 6, 4, 42⟩,
  ⟨998, 32, 6, 4, 42⟩,
  ⟨998, 34, 4, 4, 66⟩,
  ⟨998, 36, 4, 6, 64⟩,
  ⟨998, 64, 6, 4, 40⟩,
  ⟨998, 66, 4, 4, 68⟩,
  ⟨998, 68, 4, 4, 66⟩,
  ⟨998, 128, 4, 6, 42⟩,
  ⟨998, 130, 4, 6, 64⟩,
  ⟨998, 132, 4, 6, 64⟩,
  ⟨998, 160, 4, 6, 64⟩,
  ⟨998, 162, 4, 6, 80⟩,
  ⟨998, 164, 4, 6, 80⟩,
  ⟨998, 192, 4, 6, 64⟩,
  ⟨998, 194, 4, 6, 82⟩,
  ⟨998, 196, 4, 6, 80⟩,
  ⟨998, 256, 4, 6, 42⟩,
  ⟨998, 258, 4, 6, 64⟩,
  ⟨998, 260, 4, 6, 64⟩,
  ⟨998, 288, 4, 6, 64⟩,
  ⟨998, 290, 4, 6, 80⟩,
  ⟨998, 292, 4, 6, 80⟩,
  ⟨998, 320, 4, 6, 64⟩,
  ⟨998, 322, 4, 6, 82⟩,
  ⟨998, 324, 4, 6, 80⟩,
  ⟨998, 384, 4, 6, 64⟩,
  ⟨998, 386, 4, 8, 80⟩,
  ⟨998, 388, 4, 8, 80⟩,
  ⟨998, 416, 4, 8, 80⟩,
  ⟨998, 418, 3, 8, 90⟩,
  ⟨998, 420, 3, 8, 87⟩,
  ⟨998, 448, 4, 8, 80⟩,
  ⟨998, 450, 4, 8, 92⟩,
  ⟨998, 452, 3, 8, 90⟩,
  ⟨998, 512, 4, 6, 42⟩,
  ⟨998, 514, 4, 6, 64⟩,
  ⟨998, 516, 4, 6, 64⟩,
  ⟨998, 544, 4, 6, 64⟩,
  ⟨998, 546, 4, 6, 80⟩,
  ⟨998, 548, 4, 6, 80⟩,
  ⟨998, 576, 4, 6, 64⟩,
  ⟨998, 578, 4, 6, 82⟩,
  ⟨998, 580, 4, 6, 80⟩,
  ⟨998, 640, 4, 6, 64⟩,
  ⟨998, 642, 4, 8, 80⟩,
  ⟨998, 644, 4, 8, 80⟩,
  ⟨998, 672, 4, 8, 80⟩,
  ⟨998, 674, 3, 8, 90⟩,
  ⟨998, 676, 3, 8, 87⟩,
  ⟨998, 704, 4, 8, 80⟩,
  ⟨998, 706, 4, 8, 92⟩,
  ⟨998, 708, 3, 8, 90⟩,
  ⟨998, 768, 4, 6, 64⟩,
  ⟨998, 770, 4, 8, 80⟩,
  ⟨998, 772, 4, 8, 80⟩,
  ⟨998, 800, 4, 8, 80⟩,
  ⟨998, 802, 3, 8, 90⟩,
  ⟨998, 804, 3, 8, 87⟩,
  ⟨998, 832, 4, 8, 80⟩,
  ⟨998, 834, 4, 8, 92⟩,
  ⟨998, 836, 3, 8, 90⟩,
  ⟨998, 896, 3, 8, 78⟩,
  ⟨998, 898, 2, 8, 88⟩,
  ⟨998, 900, 3, 10, 85⟩,
  ⟨998, 928, 3, 10, 85⟩,
  ⟨998, 930, 2, 10, 84⟩,
  ⟨998, 932, 2, 10, 82⟩,
  ⟨998, 960, 2, 8, 88⟩,
  ⟨998, 962, 2, 10, 88⟩,
  ⟨998, 964, 2, 10, 84⟩]

theorem erdos1011PriceS10A5L7Range998Keys : erdos1011PriceS10A5L7Range998Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range998Domain 998 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range998Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range998Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range998 {R J : Nat}
    (hR : 998 ≤ R ∧ R < 999) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range998Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range998Keys erdos1011PriceS10A5L7Range998Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range998
