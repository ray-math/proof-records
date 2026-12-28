import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range562Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range562Table : List Erdos1011PriceWitness := [
  ⟨562, 2, 10, 8, 40⟩,
  ⟨562, 16, 10, 8, 40⟩,
  ⟨562, 18, 10, 10, 60⟩,
  ⟨562, 32, 10, 10, 40⟩,
  ⟨562, 34, 10, 10, 60⟩,
  ⟨562, 48, 10, 10, 60⟩,
  ⟨562, 50, 10, 10, 60⟩,
  ⟨562, 512, 10, 10, 40⟩,
  ⟨562, 514, 10, 10, 60⟩,
  ⟨562, 528, 10, 10, 60⟩,
  ⟨562, 530, 10, 10, 60⟩,
  ⟨562, 544, 8, 10, 56⟩,
  ⟨562, 546, 8, 10, 56⟩,
  ⟨562, 560, 8, 10, 56⟩,
  ⟨562, 562, 0, 10, 40⟩,
  ⟨563, 1, 10, 10, 50⟩,
  ⟨563, 2, 10, 8, 50⟩,
  ⟨563, 16, 10, 8, 50⟩,
  ⟨563, 18, 8, 10, 80⟩,
  ⟨563, 32, 10, 10, 50⟩,
  ⟨563, 33, 8, 10, 76⟩,
  ⟨563, 34, 8, 10, 78⟩,
  ⟨563, 48, 8, 10, 78⟩,
  ⟨563, 50, 8, 10, 86⟩,
  ⟨563, 512, 10, 10, 50⟩,
  ⟨563, 513, 8, 10, 76⟩,
  ⟨563, 514, 8, 10, 78⟩,
  ⟨563, 528, 8, 10, 78⟩,
  ⟨563, 530, 8, 10, 86⟩,
  ⟨563, 544, 8, 10, 76⟩,
  ⟨563, 545, 8, 10, 82⟩,
  ⟨563, 546, 8, 10, 84⟩,
  ⟨563, 560, 8, 10, 84⟩,
  ⟨563, 562, 8, 10, 76⟩,
  ⟨564, 4, 10, 8, 40⟩,
  ⟨564, 16, 10, 8, 40⟩,
  ⟨564, 20, 10, 10, 60⟩,
  ⟨564, 32, 10, 10, 40⟩,
  ⟨564, 36, 10, 10, 60⟩,
  ⟨564, 48, 10, 10, 60⟩,
  ⟨564, 52, 10, 10, 60⟩,
  ⟨564, 512, 10, 10, 40⟩,
  ⟨564, 516, 10, 10, 60⟩,
  ⟨564, 528, 10, 10, 60⟩,
  ⟨564, 532, 10, 10, 60⟩,
  ⟨564, 544, 8, 10, 56⟩,
  ⟨564, 548, 8, 10, 56⟩,
  ⟨564, 560, 8, 10, 56⟩,
  ⟨564, 564, 0, 10, 40⟩,
  ⟨565, 1, 10, 8, 50⟩,
  ⟨565, 4, 10, 6, 48⟩,
  ⟨565, 5, 10, 8, 80⟩,
  ⟨565, 16, 10, 8, 50⟩,
  ⟨565, 20, 10, 8, 80⟩,
  ⟨565, 32, 10, 10, 50⟩,
  ⟨565, 33, 8, 10, 80⟩,
  ⟨565, 36, 10, 10, 80⟩,
  ⟨565, 37, 8, 10, 90⟩,
  ⟨565, 48, 8, 10, 80⟩,
  ⟨565, 52, 8, 10, 90⟩,
  ⟨565, 512, 10, 10, 50⟩,
  ⟨565, 513, 8, 10, 80⟩,
  ⟨565, 516, 10, 10, 80⟩,
  ⟨565, 517, 8, 10, 90⟩,
  ⟨565, 528, 8, 10, 80⟩,
  ⟨565, 532, 8, 10, 90⟩,
  ⟨565, 544, 8, 10, 72⟩,
  ⟨565, 545, 6, 10, 80⟩,
  ⟨565, 548, 8, 10, 82⟩,
  ⟨565, 549, 8, 10, 74⟩,
  ⟨565, 560, 6, 10, 80⟩,
  ⟨565, 564, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range562Keys : erdos1011PriceS10A5L5Range562Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range562Domain 562 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range562Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range562Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range562 {R J : Nat}
    (hR : 562 ≤ R ∧ R < 566) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range562Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range562Keys erdos1011PriceS10A5L5Range562Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range562
