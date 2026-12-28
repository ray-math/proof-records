import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range589Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range589Table : List Erdos1011PriceWitness := [
  ⟨589, 1, 10, 6, 48⟩,
  ⟨589, 4, 10, 8, 50⟩,
  ⟨589, 5, 10, 8, 80⟩,
  ⟨589, 8, 10, 8, 50⟩,
  ⟨589, 9, 10, 8, 80⟩,
  ⟨589, 64, 10, 10, 50⟩,
  ⟨589, 65, 10, 10, 80⟩,
  ⟨589, 68, 8, 10, 80⟩,
  ⟨589, 69, 8, 10, 90⟩,
  ⟨589, 72, 8, 10, 80⟩,
  ⟨589, 73, 8, 10, 90⟩,
  ⟨589, 512, 10, 10, 50⟩,
  ⟨589, 513, 10, 10, 80⟩,
  ⟨589, 516, 8, 10, 80⟩,
  ⟨589, 517, 8, 10, 90⟩,
  ⟨589, 520, 8, 10, 80⟩,
  ⟨589, 521, 8, 10, 90⟩,
  ⟨589, 576, 8, 10, 72⟩,
  ⟨589, 577, 8, 10, 82⟩,
  ⟨589, 580, 6, 10, 80⟩,
  ⟨589, 581, 8, 10, 74⟩,
  ⟨589, 584, 6, 10, 80⟩,
  ⟨589, 585, 8, 10, 74⟩,
  ⟨590, 2, 10, 8, 50⟩,
  ⟨590, 4, 10, 10, 50⟩,
  ⟨590, 8, 10, 8, 50⟩,
  ⟨590, 10, 8, 10, 80⟩,
  ⟨590, 64, 10, 10, 50⟩,
  ⟨590, 66, 8, 10, 78⟩,
  ⟨590, 68, 8, 10, 76⟩,
  ⟨590, 72, 8, 10, 78⟩,
  ⟨590, 74, 8, 10, 86⟩,
  ⟨590, 512, 10, 10, 50⟩,
  ⟨590, 514, 8, 10, 78⟩,
  ⟨590, 516, 8, 10, 76⟩,
  ⟨590, 520, 8, 10, 78⟩,
  ⟨590, 522, 8, 10, 86⟩,
  ⟨590, 576, 8, 10, 76⟩,
  ⟨590, 578, 8, 10, 84⟩,
  ⟨590, 580, 8, 10, 82⟩,
  ⟨590, 584, 8, 10, 84⟩,
  ⟨590, 586, 8, 10, 76⟩,
  ⟨591, 1, 8, 6, 56⟩,
  ⟨591, 2, 8, 8, 56⟩,
  ⟨591, 4, 8, 8, 56⟩,
  ⟨591, 5, 8, 8, 90⟩,
  ⟨591, 8, 8, 6, 56⟩,
  ⟨591, 9, 8, 8, 90⟩,
  ⟨591, 10, 8, 8, 90⟩,
  ⟨591, 64, 8, 8, 56⟩,
  ⟨591, 65, 8, 8, 90⟩,
  ⟨591, 66, 8, 10, 88⟩,
  ⟨591, 68, 8, 10, 88⟩,
  ⟨591, 69, 8, 10, 106⟩,
  ⟨591, 72, 8, 8, 90⟩,
  ⟨591, 73, 8, 10, 108⟩,
  ⟨591, 74, 8, 10, 106⟩,
  ⟨591, 512, 8, 8, 56⟩,
  ⟨591, 513, 8, 8, 90⟩,
  ⟨591, 514, 8, 10, 88⟩,
  ⟨591, 516, 8, 10, 88⟩,
  ⟨591, 517, 8, 10, 106⟩,
  ⟨591, 520, 8, 8, 90⟩,
  ⟨591, 521, 8, 10, 108⟩,
  ⟨591, 522, 8, 10, 106⟩,
  ⟨591, 576, 8, 10, 88⟩,
  ⟨591, 577, 8, 10, 106⟩,
  ⟨591, 578, 6, 10, 100⟩,
  ⟨591, 580, 6, 10, 100⟩,
  ⟨591, 581, 6, 10, 102⟩,
  ⟨591, 584, 8, 10, 106⟩,
  ⟨591, 585, 8, 10, 108⟩,
  ⟨591, 586, 6, 10, 102⟩,
  ⟨592, 16, 10, 10, 30⟩,
  ⟨592, 64, 10, 10, 30⟩,
  ⟨592, 80, 10, 10, 40⟩,
  ⟨592, 512, 10, 10, 30⟩,
  ⟨592, 528, 10, 10, 40⟩,
  ⟨592, 576, 8, 10, 40⟩,
  ⟨592, 592, 0, 10, 30⟩]

theorem erdos1011PriceS10A5L5Range589Keys : erdos1011PriceS10A5L5Range589Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range589Domain 589 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range589Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range589Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range589 {R J : Nat}
    (hR : 589 ≤ R ∧ R < 593) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range589Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range589Keys erdos1011PriceS10A5L5Range589Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range589
