import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange806Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange806Table : List Erdos1011PriceWitness := [
  ⟨806, 2, 8, 8, 46⟩,
  ⟨806, 4, 8, 8, 46⟩,
  ⟨806, 32, 8, 8, 46⟩,
  ⟨806, 34, 8, 10, 72⟩,
  ⟨806, 36, 8, 10, 72⟩,
  ⟨806, 256, 8, 8, 46⟩,
  ⟨806, 258, 8, 10, 72⟩,
  ⟨806, 260, 8, 10, 72⟩,
  ⟨806, 288, 8, 10, 72⟩,
  ⟨806, 290, 8, 10, 86⟩,
  ⟨806, 292, 8, 10, 86⟩,
  ⟨806, 512, 8, 8, 46⟩,
  ⟨806, 514, 8, 10, 72⟩,
  ⟨806, 516, 8, 10, 72⟩,
  ⟨806, 544, 8, 10, 72⟩,
  ⟨806, 546, 8, 10, 86⟩,
  ⟨806, 548, 8, 10, 86⟩,
  ⟨806, 768, 8, 10, 72⟩,
  ⟨806, 770, 8, 10, 86⟩,
  ⟨806, 772, 8, 10, 86⟩,
  ⟨806, 800, 6, 12, 82⟩,
  ⟨806, 802, 6, 12, 82⟩,
  ⟨806, 804, 6, 12, 82⟩,
  ⟨807, 1, 8, 6, 48⟩,
  ⟨807, 2, 8, 8, 48⟩,
  ⟨807, 4, 8, 6, 48⟩,
  ⟨807, 5, 6, 8, 80⟩,
  ⟨807, 32, 8, 8, 48⟩,
  ⟨807, 33, 6, 8, 80⟩,
  ⟨807, 34, 6, 8, 80⟩,
  ⟨807, 36, 6, 8, 80⟩,
  ⟨807, 37, 6, 8, 96⟩,
  ⟨807, 256, 8, 8, 48⟩,
  ⟨807, 257, 6, 8, 80⟩,
  ⟨807, 258, 6, 8, 80⟩,
  ⟨807, 260, 6, 8, 80⟩,
  ⟨807, 261, 6, 8, 96⟩,
  ⟨807, 288, 6, 8, 80⟩,
  ⟨807, 289, 6, 10, 96⟩,
  ⟨807, 290, 6, 10, 96⟩,
  ⟨807, 292, 6, 10, 96⟩,
  ⟨807, 293, 6, 10, 102⟩,
  ⟨807, 512, 8, 8, 48⟩,
  ⟨807, 513, 6, 8, 80⟩,
  ⟨807, 514, 6, 8, 80⟩,
  ⟨807, 516, 6, 8, 80⟩,
  ⟨807, 517, 6, 8, 96⟩,
  ⟨807, 544, 6, 8, 80⟩,
  ⟨807, 545, 6, 10, 96⟩,
  ⟨807, 546, 6, 10, 96⟩,
  ⟨807, 548, 6, 10, 96⟩,
  ⟨807, 549, 6, 10, 102⟩,
  ⟨807, 768, 6, 8, 80⟩,
  ⟨807, 769, 6, 10, 96⟩,
  ⟨807, 770, 6, 10, 96⟩,
  ⟨807, 772, 6, 10, 96⟩,
  ⟨807, 773, 6, 10, 102⟩,
  ⟨807, 800, 6, 10, 96⟩,
  ⟨807, 801, 6, 12, 104⟩,
  ⟨807, 802, 4, 12, 104⟩,
  ⟨807, 804, 6, 12, 104⟩,
  ⟨807, 805, 6, 12, 100⟩,
  ⟨808, 8, 10, 8, 38⟩,
  ⟨808, 32, 10, 10, 40⟩,
  ⟨808, 40, 10, 10, 60⟩,
  ⟨808, 256, 10, 10, 40⟩,
  ⟨808, 264, 10, 10, 60⟩,
  ⟨808, 288, 8, 12, 62⟩,
  ⟨808, 296, 8, 12, 66⟩,
  ⟨808, 512, 10, 10, 40⟩,
  ⟨808, 520, 10, 10, 60⟩,
  ⟨808, 544, 8, 12, 62⟩,
  ⟨808, 552, 8, 12, 66⟩,
  ⟨808, 768, 8, 12, 62⟩,
  ⟨808, 776, 8, 12, 66⟩,
  ⟨808, 800, 6, 12, 64⟩,
  ⟨808, 808, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange806Keys : erdos1011PriceS10A7L5EdgeRange806Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange806Domain 806 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange806Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange806Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange806 {R J : Nat}
    (hR : 806 ≤ R ∧ R < 809) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange806Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange806Keys erdos1011PriceS10A7L5EdgeRange806Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange806
