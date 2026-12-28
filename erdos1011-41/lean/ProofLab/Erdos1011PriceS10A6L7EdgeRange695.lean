import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange695Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange695Table : List Erdos1011PriceWitness := [
  ⟨695, 1, 6, 4, 48⟩,
  ⟨695, 2, 6, 6, 48⟩,
  ⟨695, 4, 6, 4, 48⟩,
  ⟨695, 5, 6, 6, 78⟩,
  ⟨695, 16, 6, 4, 48⟩,
  ⟨695, 17, 6, 6, 78⟩,
  ⟨695, 18, 6, 6, 80⟩,
  ⟨695, 20, 6, 6, 80⟩,
  ⟨695, 21, 6, 6, 100⟩,
  ⟨695, 32, 6, 4, 48⟩,
  ⟨695, 33, 6, 6, 80⟩,
  ⟨695, 34, 6, 6, 80⟩,
  ⟨695, 36, 6, 6, 78⟩,
  ⟨695, 37, 6, 6, 100⟩,
  ⟨695, 128, 6, 6, 48⟩,
  ⟨695, 129, 6, 6, 80⟩,
  ⟨695, 130, 4, 8, 76⟩,
  ⟨695, 132, 6, 6, 80⟩,
  ⟨695, 133, 4, 8, 98⟩,
  ⟨695, 144, 6, 6, 80⟩,
  ⟨695, 145, 4, 8, 98⟩,
  ⟨695, 146, 4, 8, 92⟩,
  ⟨695, 148, 4, 8, 100⟩,
  ⟨695, 149, 4, 8, 108⟩,
  ⟨695, 160, 6, 6, 80⟩,
  ⟨695, 161, 4, 8, 100⟩,
  ⟨695, 162, 4, 8, 92⟩,
  ⟨695, 164, 4, 8, 98⟩,
  ⟨695, 165, 4, 8, 108⟩,
  ⟨695, 512, 6, 6, 48⟩,
  ⟨695, 513, 6, 6, 80⟩,
  ⟨695, 514, 4, 8, 76⟩,
  ⟨695, 516, 6, 6, 80⟩,
  ⟨695, 517, 4, 8, 98⟩,
  ⟨695, 528, 6, 6, 80⟩,
  ⟨695, 529, 4, 8, 98⟩,
  ⟨695, 530, 4, 8, 92⟩,
  ⟨695, 532, 4, 8, 100⟩,
  ⟨695, 533, 4, 8, 108⟩,
  ⟨695, 544, 6, 6, 80⟩,
  ⟨695, 545, 4, 8, 100⟩,
  ⟨695, 546, 4, 8, 92⟩,
  ⟨695, 548, 4, 8, 98⟩,
  ⟨695, 549, 4, 8, 108⟩,
  ⟨695, 640, 4, 8, 76⟩,
  ⟨695, 641, 4, 8, 92⟩,
  ⟨695, 642, 4, 10, 88⟩,
  ⟨695, 644, 4, 8, 92⟩,
  ⟨695, 645, 4, 8, 102⟩,
  ⟨695, 656, 4, 8, 92⟩,
  ⟨695, 657, 4, 8, 102⟩,
  ⟨695, 658, 3, 10, 97⟩,
  ⟨695, 660, 4, 10, 104⟩,
  ⟨695, 661, 4, 10, 106⟩,
  ⟨695, 672, 4, 8, 92⟩,
  ⟨695, 673, 4, 10, 104⟩,
  ⟨695, 674, 3, 10, 97⟩,
  ⟨695, 676, 4, 8, 102⟩,
  ⟨695, 677, 4, 10, 106⟩,
  ⟨696, 8, 8, 6, 40⟩,
  ⟨696, 16, 8, 8, 40⟩,
  ⟨696, 32, 8, 6, 40⟩,
  ⟨696, 40, 8, 8, 64⟩,
  ⟨696, 128, 8, 8, 40⟩,
  ⟨696, 136, 8, 8, 66⟩,
  ⟨696, 144, 6, 10, 66⟩,
  ⟨696, 160, 8, 8, 66⟩,
  ⟨696, 168, 6, 10, 78⟩,
  ⟨696, 512, 8, 8, 40⟩,
  ⟨696, 520, 8, 8, 66⟩,
  ⟨696, 528, 6, 10, 66⟩,
  ⟨696, 544, 8, 8, 66⟩,
  ⟨696, 552, 6, 10, 78⟩,
  ⟨696, 640, 6, 10, 66⟩,
  ⟨696, 648, 6, 10, 76⟩,
  ⟨696, 656, 6, 10, 76⟩,
  ⟨696, 672, 6, 10, 76⟩,
  ⟨696, 680, 6, 10, 78⟩]

theorem erdos1011PriceS10A6L7EdgeRange695Keys : erdos1011PriceS10A6L7EdgeRange695Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange695Domain 695 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange695Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange695Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange695 {R J : Nat}
    (hR : 695 ≤ R ∧ R < 697) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange695Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange695Keys erdos1011PriceS10A6L7EdgeRange695Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange695
