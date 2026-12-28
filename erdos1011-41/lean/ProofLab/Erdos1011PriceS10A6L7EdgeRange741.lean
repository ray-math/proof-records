import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange741Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange741Table : List Erdos1011PriceWitness := [
  ⟨741, 1, 8, 6, 46⟩,
  ⟨741, 4, 8, 4, 46⟩,
  ⟨741, 5, 6, 6, 76⟩,
  ⟨741, 32, 8, 6, 48⟩,
  ⟨741, 33, 6, 6, 76⟩,
  ⟨741, 36, 6, 6, 74⟩,
  ⟨741, 37, 6, 8, 90⟩,
  ⟨741, 64, 6, 8, 48⟩,
  ⟨741, 68, 6, 8, 74⟩,
  ⟨741, 128, 6, 8, 48⟩,
  ⟨741, 129, 6, 8, 74⟩,
  ⟨741, 132, 6, 8, 74⟩,
  ⟨741, 133, 6, 8, 90⟩,
  ⟨741, 160, 6, 8, 74⟩,
  ⟨741, 161, 6, 8, 90⟩,
  ⟨741, 164, 6, 8, 88⟩,
  ⟨741, 165, 6, 8, 96⟩,
  ⟨741, 192, 6, 8, 74⟩,
  ⟨741, 196, 6, 8, 90⟩,
  ⟨741, 512, 6, 8, 48⟩,
  ⟨741, 513, 6, 8, 74⟩,
  ⟨741, 516, 6, 8, 74⟩,
  ⟨741, 517, 6, 8, 90⟩,
  ⟨741, 544, 6, 8, 74⟩,
  ⟨741, 545, 6, 8, 90⟩,
  ⟨741, 548, 6, 8, 88⟩,
  ⟨741, 549, 6, 8, 96⟩,
  ⟨741, 576, 6, 8, 74⟩,
  ⟨741, 580, 6, 8, 90⟩,
  ⟨741, 640, 6, 8, 74⟩,
  ⟨741, 641, 6, 10, 90⟩,
  ⟨741, 644, 6, 8, 90⟩,
  ⟨741, 645, 6, 10, 96⟩,
  ⟨741, 672, 6, 10, 90⟩,
  ⟨741, 673, 4, 10, 96⟩,
  ⟨741, 676, 6, 10, 94⟩,
  ⟨741, 677, 6, 10, 92⟩,
  ⟨741, 704, 4, 10, 86⟩,
  ⟨741, 708, 4, 10, 92⟩,
  ⟨742, 2, 8, 6, 46⟩,
  ⟨742, 4, 6, 6, 48⟩,
  ⟨742, 32, 6, 6, 48⟩,
  ⟨742, 34, 6, 6, 74⟩,
  ⟨742, 36, 6, 8, 72⟩,
  ⟨742, 64, 8, 6, 46⟩,
  ⟨742, 66, 6, 6, 76⟩,
  ⟨742, 68, 6, 6, 74⟩,
  ⟨742, 128, 6, 8, 46⟩,
  ⟨742, 130, 6, 8, 72⟩,
  ⟨742, 132, 6, 8, 72⟩,
  ⟨742, 160, 6, 8, 72⟩,
  ⟨742, 162, 6, 8, 88⟩,
  ⟨742, 164, 6, 8, 88⟩,
  ⟨742, 192, 6, 8, 72⟩,
  ⟨742, 194, 6, 8, 90⟩,
  ⟨742, 196, 6, 8, 88⟩,
  ⟨742, 512, 6, 8, 46⟩,
  ⟨742, 514, 6, 8, 72⟩,
  ⟨742, 516, 6, 8, 72⟩,
  ⟨742, 544, 6, 8, 72⟩,
  ⟨742, 546, 6, 8, 88⟩,
  ⟨742, 548, 6, 8, 88⟩,
  ⟨742, 576, 6, 8, 72⟩,
  ⟨742, 578, 6, 8, 90⟩,
  ⟨742, 580, 6, 8, 88⟩,
  ⟨742, 640, 6, 8, 72⟩,
  ⟨742, 642, 6, 10, 88⟩,
  ⟨742, 644, 4, 10, 86⟩,
  ⟨742, 672, 4, 10, 86⟩,
  ⟨742, 674, 4, 10, 90⟩,
  ⟨742, 676, 4, 10, 86⟩,
  ⟨742, 704, 6, 10, 88⟩,
  ⟨742, 706, 4, 10, 96⟩,
  ⟨742, 708, 4, 10, 90⟩]

theorem erdos1011PriceS10A6L7EdgeRange741Keys : erdos1011PriceS10A6L7EdgeRange741Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange741Domain 741 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange741Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange741Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange741 {R J : Nat}
    (hR : 741 ≤ R ∧ R < 743) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange741Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange741Keys erdos1011PriceS10A6L7EdgeRange741Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange741
