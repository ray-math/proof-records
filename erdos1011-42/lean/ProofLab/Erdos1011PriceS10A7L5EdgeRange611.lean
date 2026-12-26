import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange611Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange611Table : List Erdos1011PriceWitness := [
  ⟨611, 1, 8, 8, 46⟩,
  ⟨611, 2, 8, 8, 46⟩,
  ⟨611, 32, 8, 8, 46⟩,
  ⟨611, 33, 8, 10, 72⟩,
  ⟨611, 34, 8, 10, 72⟩,
  ⟨611, 64, 8, 8, 46⟩,
  ⟨611, 65, 8, 10, 72⟩,
  ⟨611, 66, 8, 10, 72⟩,
  ⟨611, 96, 8, 10, 72⟩,
  ⟨611, 97, 8, 10, 86⟩,
  ⟨611, 98, 8, 10, 86⟩,
  ⟨611, 512, 8, 8, 46⟩,
  ⟨611, 513, 8, 10, 72⟩,
  ⟨611, 514, 8, 10, 72⟩,
  ⟨611, 544, 8, 10, 72⟩,
  ⟨611, 545, 8, 10, 86⟩,
  ⟨611, 546, 8, 10, 86⟩,
  ⟨611, 576, 8, 10, 72⟩,
  ⟨611, 577, 8, 10, 86⟩,
  ⟨611, 578, 8, 10, 86⟩,
  ⟨611, 608, 6, 12, 82⟩,
  ⟨611, 609, 6, 12, 82⟩,
  ⟨611, 610, 6, 12, 82⟩,
  ⟨612, 4, 10, 8, 38⟩,
  ⟨612, 32, 10, 10, 40⟩,
  ⟨612, 36, 10, 10, 60⟩,
  ⟨612, 64, 10, 10, 40⟩,
  ⟨612, 68, 10, 10, 60⟩,
  ⟨612, 96, 8, 12, 62⟩,
  ⟨612, 100, 8, 12, 66⟩,
  ⟨612, 512, 10, 10, 40⟩,
  ⟨612, 516, 10, 10, 60⟩,
  ⟨612, 544, 8, 12, 62⟩,
  ⟨612, 548, 8, 12, 66⟩,
  ⟨612, 576, 8, 12, 62⟩,
  ⟨612, 580, 8, 12, 66⟩,
  ⟨612, 608, 6, 12, 64⟩,
  ⟨612, 612, 0, 14, 56⟩,
  ⟨613, 1, 10, 6, 48⟩,
  ⟨613, 4, 10, 6, 48⟩,
  ⟨613, 5, 8, 8, 76⟩,
  ⟨613, 32, 8, 10, 50⟩,
  ⟨613, 33, 8, 10, 76⟩,
  ⟨613, 36, 8, 10, 76⟩,
  ⟨613, 37, 8, 10, 86⟩,
  ⟨613, 64, 8, 10, 50⟩,
  ⟨613, 65, 8, 10, 76⟩,
  ⟨613, 68, 8, 10, 76⟩,
  ⟨613, 69, 8, 10, 86⟩,
  ⟨613, 96, 8, 10, 76⟩,
  ⟨613, 97, 8, 10, 88⟩,
  ⟨613, 100, 8, 10, 88⟩,
  ⟨613, 101, 8, 12, 84⟩,
  ⟨613, 512, 8, 10, 50⟩,
  ⟨613, 513, 8, 10, 76⟩,
  ⟨613, 516, 8, 10, 76⟩,
  ⟨613, 517, 8, 10, 86⟩,
  ⟨613, 544, 8, 10, 76⟩,
  ⟨613, 545, 8, 10, 88⟩,
  ⟨613, 548, 8, 10, 88⟩,
  ⟨613, 549, 8, 12, 84⟩,
  ⟨613, 576, 8, 10, 76⟩,
  ⟨613, 577, 8, 10, 88⟩,
  ⟨613, 580, 8, 10, 88⟩,
  ⟨613, 581, 8, 12, 84⟩,
  ⟨613, 608, 6, 12, 80⟩,
  ⟨613, 609, 4, 12, 80⟩,
  ⟨613, 612, 4, 12, 80⟩,
  ⟨613, 613, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange611Keys : erdos1011PriceS10A7L5EdgeRange611Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange611Domain 611 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange611Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange611Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange611 {R J : Nat}
    (hR : 611 ≤ R ∧ R < 614) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange611Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange611Keys erdos1011PriceS10A7L5EdgeRange611Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange611
