import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range572Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range572Table : List Erdos1011PriceWitness := [
  ⟨572, 4, 10, 8, 50⟩,
  ⟨572, 8, 10, 10, 50⟩,
  ⟨572, 16, 10, 8, 50⟩,
  ⟨572, 20, 8, 10, 80⟩,
  ⟨572, 32, 10, 10, 50⟩,
  ⟨572, 36, 8, 10, 78⟩,
  ⟨572, 40, 8, 10, 76⟩,
  ⟨572, 48, 8, 10, 78⟩,
  ⟨572, 52, 8, 10, 86⟩,
  ⟨572, 512, 10, 10, 50⟩,
  ⟨572, 516, 8, 10, 78⟩,
  ⟨572, 520, 8, 10, 76⟩,
  ⟨572, 528, 8, 10, 78⟩,
  ⟨572, 532, 8, 10, 86⟩,
  ⟨572, 544, 8, 10, 76⟩,
  ⟨572, 548, 8, 10, 84⟩,
  ⟨572, 552, 8, 10, 82⟩,
  ⟨572, 560, 8, 10, 84⟩,
  ⟨572, 564, 8, 10, 76⟩,
  ⟨573, 1, 8, 6, 56⟩,
  ⟨573, 4, 8, 6, 56⟩,
  ⟨573, 5, 8, 8, 90⟩,
  ⟨573, 8, 8, 8, 56⟩,
  ⟨573, 9, 8, 8, 90⟩,
  ⟨573, 16, 8, 8, 56⟩,
  ⟨573, 20, 8, 8, 90⟩,
  ⟨573, 32, 8, 8, 56⟩,
  ⟨573, 33, 8, 8, 90⟩,
  ⟨573, 36, 8, 8, 90⟩,
  ⟨573, 37, 8, 10, 108⟩,
  ⟨573, 40, 8, 10, 88⟩,
  ⟨573, 41, 8, 10, 106⟩,
  ⟨573, 48, 8, 10, 88⟩,
  ⟨573, 52, 8, 10, 106⟩,
  ⟨573, 512, 8, 8, 56⟩,
  ⟨573, 513, 8, 8, 90⟩,
  ⟨573, 516, 8, 8, 90⟩,
  ⟨573, 517, 8, 10, 108⟩,
  ⟨573, 520, 8, 10, 88⟩,
  ⟨573, 521, 8, 10, 106⟩,
  ⟨573, 528, 8, 10, 88⟩,
  ⟨573, 532, 8, 10, 106⟩,
  ⟨573, 544, 8, 10, 88⟩,
  ⟨573, 545, 8, 10, 106⟩,
  ⟨573, 548, 8, 10, 106⟩,
  ⟨573, 549, 8, 10, 108⟩,
  ⟨573, 552, 6, 10, 100⟩,
  ⟨573, 553, 6, 10, 102⟩,
  ⟨573, 560, 6, 10, 100⟩,
  ⟨573, 564, 6, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range572Keys : erdos1011PriceS10A5L5Range572Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range572Domain 572 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range572Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range572Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range572 {R J : Nat}
    (hR : 572 ≤ R ∧ R < 574) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range572Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range572Keys erdos1011PriceS10A5L5Range572Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range572
