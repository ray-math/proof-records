import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range397Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range397Table : List Erdos1011PriceWitness := [
  ⟨397, 1, 10, 6, 48⟩,
  ⟨397, 4, 10, 8, 50⟩,
  ⟨397, 5, 10, 8, 80⟩,
  ⟨397, 8, 10, 8, 50⟩,
  ⟨397, 9, 10, 8, 80⟩,
  ⟨397, 128, 10, 10, 50⟩,
  ⟨397, 129, 10, 10, 80⟩,
  ⟨397, 132, 8, 10, 80⟩,
  ⟨397, 133, 8, 10, 90⟩,
  ⟨397, 136, 8, 10, 80⟩,
  ⟨397, 137, 8, 10, 90⟩,
  ⟨397, 256, 10, 10, 50⟩,
  ⟨397, 257, 10, 10, 80⟩,
  ⟨397, 260, 8, 10, 80⟩,
  ⟨397, 261, 8, 10, 90⟩,
  ⟨397, 264, 8, 10, 80⟩,
  ⟨397, 265, 8, 10, 90⟩,
  ⟨397, 384, 8, 10, 72⟩,
  ⟨397, 385, 8, 10, 82⟩,
  ⟨397, 388, 6, 10, 80⟩,
  ⟨397, 389, 8, 10, 74⟩,
  ⟨397, 392, 6, 10, 80⟩,
  ⟨397, 393, 8, 10, 74⟩,
  ⟨398, 2, 10, 8, 50⟩,
  ⟨398, 4, 10, 10, 50⟩,
  ⟨398, 8, 10, 8, 50⟩,
  ⟨398, 10, 8, 10, 80⟩,
  ⟨398, 128, 10, 10, 50⟩,
  ⟨398, 130, 8, 10, 78⟩,
  ⟨398, 132, 8, 10, 76⟩,
  ⟨398, 136, 8, 10, 78⟩,
  ⟨398, 138, 8, 10, 86⟩,
  ⟨398, 256, 10, 10, 50⟩,
  ⟨398, 258, 8, 10, 78⟩,
  ⟨398, 260, 8, 10, 76⟩,
  ⟨398, 264, 8, 10, 78⟩,
  ⟨398, 266, 8, 10, 86⟩,
  ⟨398, 384, 8, 10, 76⟩,
  ⟨398, 386, 8, 10, 84⟩,
  ⟨398, 388, 8, 10, 82⟩,
  ⟨398, 392, 8, 10, 84⟩,
  ⟨398, 394, 8, 10, 76⟩,
  ⟨399, 1, 8, 6, 56⟩,
  ⟨399, 2, 8, 8, 56⟩,
  ⟨399, 4, 8, 8, 56⟩,
  ⟨399, 5, 8, 8, 90⟩,
  ⟨399, 8, 8, 6, 56⟩,
  ⟨399, 9, 8, 8, 90⟩,
  ⟨399, 10, 8, 8, 90⟩,
  ⟨399, 128, 8, 8, 56⟩,
  ⟨399, 129, 8, 8, 90⟩,
  ⟨399, 130, 8, 10, 88⟩,
  ⟨399, 132, 8, 10, 88⟩,
  ⟨399, 133, 8, 10, 106⟩,
  ⟨399, 136, 8, 8, 90⟩,
  ⟨399, 137, 8, 10, 108⟩,
  ⟨399, 138, 8, 10, 106⟩,
  ⟨399, 256, 8, 8, 56⟩,
  ⟨399, 257, 8, 8, 90⟩,
  ⟨399, 258, 8, 10, 88⟩,
  ⟨399, 260, 8, 10, 88⟩,
  ⟨399, 261, 8, 10, 106⟩,
  ⟨399, 264, 8, 8, 90⟩,
  ⟨399, 265, 8, 10, 108⟩,
  ⟨399, 266, 8, 10, 106⟩,
  ⟨399, 384, 8, 10, 88⟩,
  ⟨399, 385, 8, 10, 106⟩,
  ⟨399, 386, 6, 10, 100⟩,
  ⟨399, 388, 6, 10, 100⟩,
  ⟨399, 389, 6, 10, 102⟩,
  ⟨399, 392, 8, 10, 106⟩,
  ⟨399, 393, 8, 10, 108⟩,
  ⟨399, 394, 6, 10, 102⟩,
  ⟨400, 16, 10, 10, 30⟩,
  ⟨400, 128, 10, 10, 30⟩,
  ⟨400, 144, 10, 10, 40⟩,
  ⟨400, 256, 10, 10, 30⟩,
  ⟨400, 272, 10, 10, 40⟩,
  ⟨400, 384, 8, 10, 40⟩,
  ⟨400, 400, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range397Keys : erdos1011PriceS10A5L5Range397Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range397Domain 397 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range397Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range397Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range397 {R J : Nat}
    (hR : 397 ≤ R ∧ R < 401) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range397Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range397Keys erdos1011PriceS10A5L5Range397Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range397
