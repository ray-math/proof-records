import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range693Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 4, 48⟩,
  ⟨693, 4, 8, 4, 48⟩,
  ⟨693, 5, 6, 6, 76⟩,
  ⟨693, 16, 8, 6, 50⟩,
  ⟨693, 17, 6, 6, 76⟩,
  ⟨693, 20, 6, 6, 78⟩,
  ⟨693, 21, 6, 6, 92⟩,
  ⟨693, 32, 8, 6, 50⟩,
  ⟨693, 33, 6, 6, 76⟩,
  ⟨693, 36, 6, 6, 76⟩,
  ⟨693, 37, 6, 6, 88⟩,
  ⟨693, 128, 8, 4, 48⟩,
  ⟨693, 129, 6, 6, 76⟩,
  ⟨693, 132, 6, 4, 76⟩,
  ⟨693, 133, 6, 6, 88⟩,
  ⟨693, 144, 6, 6, 76⟩,
  ⟨693, 145, 6, 6, 88⟩,
  ⟨693, 148, 6, 6, 90⟩,
  ⟨693, 149, 6, 6, 94⟩,
  ⟨693, 160, 6, 6, 78⟩,
  ⟨693, 161, 6, 6, 92⟩,
  ⟨693, 164, 6, 6, 90⟩,
  ⟨693, 165, 6, 6, 94⟩,
  ⟨693, 512, 6, 8, 44⟩,
  ⟨693, 513, 6, 8, 70⟩,
  ⟨693, 516, 6, 8, 70⟩,
  ⟨693, 517, 4, 8, 84⟩,
  ⟨693, 528, 4, 8, 68⟩,
  ⟨693, 529, 4, 8, 78⟩,
  ⟨693, 532, 4, 8, 80⟩,
  ⟨693, 533, 4, 8, 84⟩,
  ⟨693, 544, 4, 8, 68⟩,
  ⟨693, 545, 4, 8, 78⟩,
  ⟨693, 548, 4, 8, 78⟩,
  ⟨693, 549, 4, 8, 80⟩,
  ⟨693, 640, 6, 8, 70⟩,
  ⟨693, 641, 4, 8, 84⟩,
  ⟨693, 644, 4, 8, 84⟩,
  ⟨693, 645, 4, 8, 86⟩,
  ⟨693, 656, 4, 8, 78⟩,
  ⟨693, 657, 4, 8, 80⟩,
  ⟨693, 660, 4, 8, 82⟩,
  ⟨693, 661, 4, 8, 80⟩,
  ⟨693, 672, 4, 8, 80⟩,
  ⟨693, 673, 4, 8, 84⟩,
  ⟨693, 676, 4, 8, 82⟩,
  ⟨693, 677, 4, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range693Keys : erdos1011PriceS10A5L9Range693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range693Domain 693 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 694) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range693Keys erdos1011PriceS10A5L9Range693Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range693
