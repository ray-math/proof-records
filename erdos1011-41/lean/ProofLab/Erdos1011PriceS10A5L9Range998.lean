import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range998Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range998Table : List Erdos1011PriceWitness := [
  ⟨998, 2, 6, 4, 40⟩,
  ⟨998, 4, 6, 4, 42⟩,
  ⟨998, 32, 6, 4, 42⟩,
  ⟨998, 34, 4, 4, 66⟩,
  ⟨998, 36, 4, 6, 64⟩,
  ⟨998, 64, 4, 6, 42⟩,
  ⟨998, 66, 4, 6, 64⟩,
  ⟨998, 68, 4, 6, 64⟩,
  ⟨998, 128, 4, 6, 42⟩,
  ⟨998, 130, 4, 6, 64⟩,
  ⟨998, 132, 4, 6, 64⟩,
  ⟨998, 160, 4, 6, 64⟩,
  ⟨998, 162, 4, 6, 80⟩,
  ⟨998, 164, 4, 6, 80⟩,
  ⟨998, 256, 6, 4, 40⟩,
  ⟨998, 258, 4, 4, 68⟩,
  ⟨998, 260, 4, 4, 66⟩,
  ⟨998, 288, 4, 4, 66⟩,
  ⟨998, 290, 4, 6, 82⟩,
  ⟨998, 292, 4, 6, 78⟩,
  ⟨998, 320, 4, 6, 64⟩,
  ⟨998, 322, 4, 6, 82⟩,
  ⟨998, 324, 4, 6, 80⟩,
  ⟨998, 512, 4, 6, 42⟩,
  ⟨998, 514, 4, 6, 64⟩,
  ⟨998, 516, 4, 6, 64⟩,
  ⟨998, 544, 4, 6, 64⟩,
  ⟨998, 546, 4, 6, 80⟩,
  ⟨998, 548, 4, 6, 80⟩,
  ⟨998, 576, 4, 6, 64⟩,
  ⟨998, 578, 4, 8, 80⟩,
  ⟨998, 580, 4, 8, 80⟩,
  ⟨998, 640, 4, 6, 64⟩,
  ⟨998, 642, 4, 8, 80⟩,
  ⟨998, 644, 3, 8, 80⟩,
  ⟨998, 672, 4, 8, 80⟩,
  ⟨998, 674, 3, 8, 90⟩,
  ⟨998, 676, 3, 8, 87⟩,
  ⟨998, 768, 4, 6, 64⟩,
  ⟨998, 770, 4, 6, 82⟩,
  ⟨998, 772, 4, 6, 80⟩,
  ⟨998, 800, 4, 6, 80⟩,
  ⟨998, 802, 4, 8, 92⟩,
  ⟨998, 804, 3, 8, 88⟩,
  ⟨998, 832, 4, 8, 80⟩,
  ⟨998, 834, 4, 8, 92⟩,
  ⟨998, 836, 3, 8, 90⟩]

theorem erdos1011PriceS10A5L9Range998Keys : erdos1011PriceS10A5L9Range998Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range998Domain 998 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range998Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range998Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range998 {R J : Nat}
    (hR : 998 ≤ R ∧ R < 999) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range998Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range998Keys erdos1011PriceS10A5L9Range998Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range998
