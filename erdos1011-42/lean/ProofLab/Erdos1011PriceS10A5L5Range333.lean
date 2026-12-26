import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range333Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range333Table : List Erdos1011PriceWitness := [
  ⟨333, 1, 10, 6, 48⟩,
  ⟨333, 4, 10, 8, 50⟩,
  ⟨333, 5, 10, 8, 80⟩,
  ⟨333, 8, 10, 8, 50⟩,
  ⟨333, 9, 10, 8, 80⟩,
  ⟨333, 64, 10, 10, 50⟩,
  ⟨333, 65, 10, 10, 80⟩,
  ⟨333, 68, 8, 10, 80⟩,
  ⟨333, 69, 8, 10, 90⟩,
  ⟨333, 72, 8, 10, 80⟩,
  ⟨333, 73, 8, 10, 90⟩,
  ⟨333, 256, 10, 10, 50⟩,
  ⟨333, 257, 10, 10, 80⟩,
  ⟨333, 260, 8, 10, 80⟩,
  ⟨333, 261, 8, 10, 90⟩,
  ⟨333, 264, 8, 10, 80⟩,
  ⟨333, 265, 8, 10, 90⟩,
  ⟨333, 320, 8, 10, 72⟩,
  ⟨333, 321, 8, 10, 82⟩,
  ⟨333, 324, 6, 10, 80⟩,
  ⟨333, 325, 8, 10, 74⟩,
  ⟨333, 328, 6, 10, 80⟩,
  ⟨333, 329, 8, 10, 74⟩,
  ⟨334, 2, 10, 8, 50⟩,
  ⟨334, 4, 10, 10, 50⟩,
  ⟨334, 8, 10, 8, 50⟩,
  ⟨334, 10, 8, 10, 80⟩,
  ⟨334, 64, 10, 10, 50⟩,
  ⟨334, 66, 8, 10, 78⟩,
  ⟨334, 68, 8, 10, 76⟩,
  ⟨334, 72, 8, 10, 78⟩,
  ⟨334, 74, 8, 10, 86⟩,
  ⟨334, 256, 10, 10, 50⟩,
  ⟨334, 258, 8, 10, 78⟩,
  ⟨334, 260, 8, 10, 76⟩,
  ⟨334, 264, 8, 10, 78⟩,
  ⟨334, 266, 8, 10, 86⟩,
  ⟨334, 320, 8, 10, 76⟩,
  ⟨334, 322, 8, 10, 84⟩,
  ⟨334, 324, 8, 10, 82⟩,
  ⟨334, 328, 8, 10, 84⟩,
  ⟨334, 330, 8, 10, 76⟩,
  ⟨335, 1, 8, 6, 56⟩,
  ⟨335, 2, 8, 8, 56⟩,
  ⟨335, 4, 8, 8, 56⟩,
  ⟨335, 5, 8, 8, 90⟩,
  ⟨335, 8, 8, 6, 56⟩,
  ⟨335, 9, 8, 8, 90⟩,
  ⟨335, 10, 8, 8, 90⟩,
  ⟨335, 64, 8, 8, 56⟩,
  ⟨335, 65, 8, 8, 90⟩,
  ⟨335, 66, 8, 10, 88⟩,
  ⟨335, 68, 8, 10, 88⟩,
  ⟨335, 69, 8, 10, 106⟩,
  ⟨335, 72, 8, 8, 90⟩,
  ⟨335, 73, 8, 10, 108⟩,
  ⟨335, 74, 8, 10, 106⟩,
  ⟨335, 256, 8, 8, 56⟩,
  ⟨335, 257, 8, 8, 90⟩,
  ⟨335, 258, 8, 10, 88⟩,
  ⟨335, 260, 8, 10, 88⟩,
  ⟨335, 261, 8, 10, 106⟩,
  ⟨335, 264, 8, 8, 90⟩,
  ⟨335, 265, 8, 10, 108⟩,
  ⟨335, 266, 8, 10, 106⟩,
  ⟨335, 320, 8, 10, 88⟩,
  ⟨335, 321, 8, 10, 106⟩,
  ⟨335, 322, 6, 10, 100⟩,
  ⟨335, 324, 6, 10, 100⟩,
  ⟨335, 325, 6, 10, 102⟩,
  ⟨335, 328, 8, 10, 106⟩,
  ⟨335, 329, 8, 10, 108⟩,
  ⟨335, 330, 6, 10, 102⟩,
  ⟨336, 16, 10, 10, 30⟩,
  ⟨336, 64, 10, 10, 30⟩,
  ⟨336, 80, 10, 10, 40⟩,
  ⟨336, 256, 10, 10, 30⟩,
  ⟨336, 272, 10, 10, 40⟩,
  ⟨336, 320, 8, 10, 40⟩,
  ⟨336, 336, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range333Keys : erdos1011PriceS10A5L5Range333Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range333Domain 333 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range333Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range333Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range333 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 337) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range333Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range333Keys erdos1011PriceS10A5L5Range333Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range333
