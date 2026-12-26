import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range653Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range653Table : List Erdos1011PriceWitness := [
  ⟨653, 1, 10, 6, 48⟩,
  ⟨653, 4, 10, 8, 50⟩,
  ⟨653, 5, 10, 8, 80⟩,
  ⟨653, 8, 10, 8, 50⟩,
  ⟨653, 9, 10, 8, 80⟩,
  ⟨653, 128, 10, 10, 50⟩,
  ⟨653, 129, 10, 10, 80⟩,
  ⟨653, 132, 8, 10, 80⟩,
  ⟨653, 133, 8, 10, 90⟩,
  ⟨653, 136, 8, 10, 80⟩,
  ⟨653, 137, 8, 10, 90⟩,
  ⟨653, 512, 10, 10, 50⟩,
  ⟨653, 513, 10, 10, 80⟩,
  ⟨653, 516, 8, 10, 80⟩,
  ⟨653, 517, 8, 10, 90⟩,
  ⟨653, 520, 8, 10, 80⟩,
  ⟨653, 521, 8, 10, 90⟩,
  ⟨653, 640, 8, 10, 72⟩,
  ⟨653, 641, 8, 10, 82⟩,
  ⟨653, 644, 6, 10, 80⟩,
  ⟨653, 645, 8, 10, 74⟩,
  ⟨653, 648, 6, 10, 80⟩,
  ⟨653, 649, 8, 10, 74⟩,
  ⟨654, 2, 10, 8, 50⟩,
  ⟨654, 4, 10, 10, 50⟩,
  ⟨654, 8, 10, 8, 50⟩,
  ⟨654, 10, 8, 10, 80⟩,
  ⟨654, 128, 10, 10, 50⟩,
  ⟨654, 130, 8, 10, 78⟩,
  ⟨654, 132, 8, 10, 76⟩,
  ⟨654, 136, 8, 10, 78⟩,
  ⟨654, 138, 8, 10, 86⟩,
  ⟨654, 512, 10, 10, 50⟩,
  ⟨654, 514, 8, 10, 78⟩,
  ⟨654, 516, 8, 10, 76⟩,
  ⟨654, 520, 8, 10, 78⟩,
  ⟨654, 522, 8, 10, 86⟩,
  ⟨654, 640, 8, 10, 76⟩,
  ⟨654, 642, 8, 10, 84⟩,
  ⟨654, 644, 8, 10, 82⟩,
  ⟨654, 648, 8, 10, 84⟩,
  ⟨654, 650, 8, 10, 76⟩,
  ⟨655, 1, 8, 6, 56⟩,
  ⟨655, 2, 8, 8, 56⟩,
  ⟨655, 4, 8, 8, 56⟩,
  ⟨655, 5, 8, 8, 90⟩,
  ⟨655, 8, 8, 6, 56⟩,
  ⟨655, 9, 8, 8, 90⟩,
  ⟨655, 10, 8, 8, 90⟩,
  ⟨655, 128, 8, 8, 56⟩,
  ⟨655, 129, 8, 8, 90⟩,
  ⟨655, 130, 8, 10, 88⟩,
  ⟨655, 132, 8, 10, 88⟩,
  ⟨655, 133, 8, 10, 106⟩,
  ⟨655, 136, 8, 8, 90⟩,
  ⟨655, 137, 8, 10, 108⟩,
  ⟨655, 138, 8, 10, 106⟩,
  ⟨655, 512, 8, 8, 56⟩,
  ⟨655, 513, 8, 8, 90⟩,
  ⟨655, 514, 8, 10, 88⟩,
  ⟨655, 516, 8, 10, 88⟩,
  ⟨655, 517, 8, 10, 106⟩,
  ⟨655, 520, 8, 8, 90⟩,
  ⟨655, 521, 8, 10, 108⟩,
  ⟨655, 522, 8, 10, 106⟩,
  ⟨655, 640, 8, 10, 88⟩,
  ⟨655, 641, 8, 10, 106⟩,
  ⟨655, 642, 6, 10, 100⟩,
  ⟨655, 644, 6, 10, 100⟩,
  ⟨655, 645, 6, 10, 102⟩,
  ⟨655, 648, 8, 10, 106⟩,
  ⟨655, 649, 8, 10, 108⟩,
  ⟨655, 650, 6, 10, 102⟩,
  ⟨656, 16, 10, 10, 30⟩,
  ⟨656, 128, 10, 10, 30⟩,
  ⟨656, 144, 10, 10, 40⟩,
  ⟨656, 512, 10, 10, 30⟩,
  ⟨656, 528, 10, 10, 40⟩,
  ⟨656, 640, 8, 10, 40⟩,
  ⟨656, 656, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range653Keys : erdos1011PriceS10A5L5Range653Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range653Domain 653 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range653Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range653Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range653 {R J : Nat}
    (hR : 653 ≤ R ∧ R < 657) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range653Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range653Keys erdos1011PriceS10A5L5Range653Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range653
