import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range566Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 10, 8, 50⟩,
  ⟨566, 4, 10, 8, 50⟩,
  ⟨566, 16, 10, 6, 48⟩,
  ⟨566, 18, 10, 8, 80⟩,
  ⟨566, 20, 10, 8, 80⟩,
  ⟨566, 32, 10, 10, 50⟩,
  ⟨566, 34, 8, 10, 80⟩,
  ⟨566, 36, 8, 10, 80⟩,
  ⟨566, 48, 10, 10, 80⟩,
  ⟨566, 50, 8, 10, 90⟩,
  ⟨566, 52, 8, 10, 90⟩,
  ⟨566, 512, 10, 10, 50⟩,
  ⟨566, 514, 8, 10, 80⟩,
  ⟨566, 516, 8, 10, 80⟩,
  ⟨566, 528, 10, 10, 80⟩,
  ⟨566, 530, 8, 10, 90⟩,
  ⟨566, 532, 8, 10, 90⟩,
  ⟨566, 544, 8, 10, 72⟩,
  ⟨566, 546, 6, 10, 80⟩,
  ⟨566, 548, 6, 10, 80⟩,
  ⟨566, 560, 8, 10, 82⟩,
  ⟨566, 562, 8, 10, 74⟩,
  ⟨566, 564, 8, 10, 74⟩,
  ⟨567, 1, 8, 8, 56⟩,
  ⟨567, 2, 8, 8, 56⟩,
  ⟨567, 4, 8, 6, 56⟩,
  ⟨567, 5, 8, 8, 90⟩,
  ⟨567, 16, 8, 6, 56⟩,
  ⟨567, 18, 8, 8, 90⟩,
  ⟨567, 20, 8, 8, 90⟩,
  ⟨567, 32, 8, 8, 56⟩,
  ⟨567, 33, 8, 10, 88⟩,
  ⟨567, 34, 8, 10, 88⟩,
  ⟨567, 36, 8, 8, 90⟩,
  ⟨567, 37, 8, 10, 106⟩,
  ⟨567, 48, 8, 8, 90⟩,
  ⟨567, 50, 8, 10, 106⟩,
  ⟨567, 52, 8, 10, 108⟩,
  ⟨567, 512, 8, 8, 56⟩,
  ⟨567, 513, 8, 10, 88⟩,
  ⟨567, 514, 8, 10, 88⟩,
  ⟨567, 516, 8, 8, 90⟩,
  ⟨567, 517, 8, 10, 106⟩,
  ⟨567, 528, 8, 8, 90⟩,
  ⟨567, 530, 8, 10, 106⟩,
  ⟨567, 532, 8, 10, 108⟩,
  ⟨567, 544, 8, 10, 88⟩,
  ⟨567, 545, 6, 10, 100⟩,
  ⟨567, 546, 6, 10, 100⟩,
  ⟨567, 548, 8, 10, 106⟩,
  ⟨567, 549, 6, 10, 102⟩,
  ⟨567, 560, 8, 10, 106⟩,
  ⟨567, 562, 6, 10, 102⟩,
  ⟨567, 564, 8, 10, 108⟩,
  ⟨568, 8, 10, 10, 40⟩,
  ⟨568, 16, 10, 10, 40⟩,
  ⟨568, 32, 10, 10, 40⟩,
  ⟨568, 40, 10, 10, 60⟩,
  ⟨568, 48, 10, 10, 60⟩,
  ⟨568, 512, 10, 10, 40⟩,
  ⟨568, 520, 10, 10, 60⟩,
  ⟨568, 528, 10, 10, 60⟩,
  ⟨568, 544, 8, 10, 60⟩,
  ⟨568, 552, 8, 10, 58⟩,
  ⟨568, 560, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L5Range566Keys : erdos1011PriceS10A5L5Range566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range566Domain 566 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 569) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range566Keys erdos1011PriceS10A5L5Range566Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range566
