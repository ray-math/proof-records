import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range997Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range997Table : List Erdos1011PriceWitness := [
  ⟨997, 1, 6, 4, 40⟩,
  ⟨997, 4, 6, 2, 40⟩,
  ⟨997, 5, 4, 4, 68⟩,
  ⟨997, 32, 6, 4, 42⟩,
  ⟨997, 33, 4, 4, 68⟩,
  ⟨997, 36, 4, 4, 66⟩,
  ⟨997, 37, 4, 6, 82⟩,
  ⟨997, 64, 6, 6, 42⟩,
  ⟨997, 65, 4, 6, 66⟩,
  ⟨997, 68, 4, 6, 66⟩,
  ⟨997, 69, 4, 6, 82⟩,
  ⟨997, 128, 6, 6, 42⟩,
  ⟨997, 129, 4, 6, 66⟩,
  ⟨997, 132, 4, 6, 66⟩,
  ⟨997, 133, 4, 6, 82⟩,
  ⟨997, 160, 4, 6, 66⟩,
  ⟨997, 161, 4, 6, 82⟩,
  ⟨997, 164, 4, 6, 80⟩,
  ⟨997, 165, 4, 6, 92⟩,
  ⟨997, 256, 6, 6, 42⟩,
  ⟨997, 260, 4, 6, 66⟩,
  ⟨997, 288, 4, 6, 66⟩,
  ⟨997, 292, 4, 6, 80⟩,
  ⟨997, 320, 4, 6, 66⟩,
  ⟨997, 324, 4, 6, 82⟩,
  ⟨997, 512, 6, 6, 42⟩,
  ⟨997, 513, 4, 6, 66⟩,
  ⟨997, 516, 4, 6, 66⟩,
  ⟨997, 517, 4, 6, 82⟩,
  ⟨997, 544, 4, 6, 66⟩,
  ⟨997, 545, 4, 6, 82⟩,
  ⟨997, 548, 4, 6, 80⟩,
  ⟨997, 549, 4, 6, 92⟩,
  ⟨997, 576, 4, 6, 66⟩,
  ⟨997, 577, 4, 8, 82⟩,
  ⟨997, 580, 4, 6, 82⟩,
  ⟨997, 581, 4, 8, 92⟩,
  ⟨997, 640, 4, 6, 66⟩,
  ⟨997, 641, 4, 8, 82⟩,
  ⟨997, 644, 4, 6, 82⟩,
  ⟨997, 645, 4, 8, 92⟩,
  ⟨997, 672, 4, 8, 82⟩,
  ⟨997, 673, 4, 8, 92⟩,
  ⟨997, 676, 4, 8, 90⟩,
  ⟨997, 677, 4, 8, 96⟩,
  ⟨997, 768, 4, 6, 66⟩,
  ⟨997, 772, 4, 6, 82⟩,
  ⟨997, 800, 4, 8, 82⟩,
  ⟨997, 804, 3, 8, 90⟩,
  ⟨997, 832, 4, 8, 82⟩,
  ⟨997, 836, 3, 8, 92⟩]

theorem erdos1011PriceS10A5L9Range997Keys : erdos1011PriceS10A5L9Range997Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range997Domain 997 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range997Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range997Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range997 {R J : Nat}
    (hR : 997 ≤ R ∧ R < 998) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range997Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range997Keys erdos1011PriceS10A5L9Range997Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range997
