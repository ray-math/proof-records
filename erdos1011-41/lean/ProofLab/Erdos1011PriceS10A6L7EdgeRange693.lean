import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange693Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange693Table : List Erdos1011PriceWitness := [
  ⟨693, 1, 8, 4, 50⟩,
  ⟨693, 4, 8, 4, 50⟩,
  ⟨693, 5, 8, 6, 80⟩,
  ⟨693, 16, 8, 6, 52⟩,
  ⟨693, 17, 8, 6, 82⟩,
  ⟨693, 20, 8, 6, 84⟩,
  ⟨693, 21, 8, 6, 100⟩,
  ⟨693, 32, 8, 6, 52⟩,
  ⟨693, 33, 8, 6, 84⟩,
  ⟨693, 36, 8, 6, 82⟩,
  ⟨693, 37, 8, 6, 100⟩,
  ⟨693, 128, 8, 8, 52⟩,
  ⟨693, 129, 6, 8, 82⟩,
  ⟨693, 132, 6, 8, 82⟩,
  ⟨693, 133, 6, 8, 96⟩,
  ⟨693, 144, 6, 8, 82⟩,
  ⟨693, 145, 6, 8, 96⟩,
  ⟨693, 148, 6, 8, 98⟩,
  ⟨693, 149, 6, 8, 102⟩,
  ⟨693, 160, 6, 8, 82⟩,
  ⟨693, 161, 6, 8, 98⟩,
  ⟨693, 164, 6, 8, 96⟩,
  ⟨693, 165, 6, 8, 102⟩,
  ⟨693, 512, 8, 8, 52⟩,
  ⟨693, 513, 6, 8, 82⟩,
  ⟨693, 516, 6, 8, 82⟩,
  ⟨693, 517, 6, 8, 96⟩,
  ⟨693, 528, 6, 8, 82⟩,
  ⟨693, 529, 6, 8, 96⟩,
  ⟨693, 532, 6, 8, 98⟩,
  ⟨693, 533, 6, 8, 102⟩,
  ⟨693, 544, 6, 8, 82⟩,
  ⟨693, 545, 6, 8, 98⟩,
  ⟨693, 548, 6, 8, 96⟩,
  ⟨693, 549, 6, 8, 102⟩,
  ⟨693, 640, 6, 10, 74⟩,
  ⟨693, 641, 4, 10, 90⟩,
  ⟨693, 644, 4, 10, 90⟩,
  ⟨693, 645, 4, 10, 94⟩,
  ⟨693, 656, 4, 10, 84⟩,
  ⟨693, 657, 4, 10, 88⟩,
  ⟨693, 660, 4, 10, 90⟩,
  ⟨693, 661, 4, 10, 88⟩,
  ⟨693, 672, 4, 10, 84⟩,
  ⟨693, 673, 4, 10, 90⟩,
  ⟨693, 676, 4, 10, 88⟩,
  ⟨693, 677, 4, 10, 88⟩]

theorem erdos1011PriceS10A6L7EdgeRange693Keys : erdos1011PriceS10A6L7EdgeRange693Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange693Domain 693 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange693Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange693Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange693 {R J : Nat}
    (hR : 693 ≤ R ∧ R < 694) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange693Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange693Keys erdos1011PriceS10A6L7EdgeRange693Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange693
