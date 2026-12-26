import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range661Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range661Table : List Erdos1011PriceWitness := [
  ⟨661, 1, 10, 8, 50⟩,
  ⟨661, 4, 10, 6, 48⟩,
  ⟨661, 5, 10, 8, 80⟩,
  ⟨661, 16, 10, 8, 50⟩,
  ⟨661, 20, 10, 8, 80⟩,
  ⟨661, 128, 10, 10, 50⟩,
  ⟨661, 129, 8, 10, 80⟩,
  ⟨661, 132, 10, 10, 80⟩,
  ⟨661, 133, 8, 10, 90⟩,
  ⟨661, 144, 8, 10, 80⟩,
  ⟨661, 148, 8, 10, 90⟩,
  ⟨661, 512, 10, 10, 50⟩,
  ⟨661, 513, 8, 10, 80⟩,
  ⟨661, 516, 10, 10, 80⟩,
  ⟨661, 517, 8, 10, 90⟩,
  ⟨661, 528, 8, 10, 80⟩,
  ⟨661, 532, 8, 10, 90⟩,
  ⟨661, 640, 8, 10, 72⟩,
  ⟨661, 641, 6, 10, 80⟩,
  ⟨661, 644, 8, 10, 82⟩,
  ⟨661, 645, 8, 10, 74⟩,
  ⟨661, 656, 6, 10, 80⟩,
  ⟨661, 660, 8, 10, 74⟩,
  ⟨662, 2, 10, 8, 50⟩,
  ⟨662, 4, 10, 8, 50⟩,
  ⟨662, 16, 10, 6, 48⟩,
  ⟨662, 18, 10, 8, 80⟩,
  ⟨662, 20, 10, 8, 80⟩,
  ⟨662, 128, 10, 10, 50⟩,
  ⟨662, 130, 8, 10, 80⟩,
  ⟨662, 132, 8, 10, 80⟩,
  ⟨662, 144, 10, 10, 80⟩,
  ⟨662, 146, 8, 10, 90⟩,
  ⟨662, 148, 8, 10, 90⟩,
  ⟨662, 512, 10, 10, 50⟩,
  ⟨662, 514, 8, 10, 80⟩,
  ⟨662, 516, 8, 10, 80⟩,
  ⟨662, 528, 10, 10, 80⟩,
  ⟨662, 530, 8, 10, 90⟩,
  ⟨662, 532, 8, 10, 90⟩,
  ⟨662, 640, 8, 10, 72⟩,
  ⟨662, 642, 6, 10, 80⟩,
  ⟨662, 644, 6, 10, 80⟩,
  ⟨662, 656, 8, 10, 82⟩,
  ⟨662, 658, 8, 10, 74⟩,
  ⟨662, 660, 8, 10, 74⟩,
  ⟨663, 1, 8, 8, 56⟩,
  ⟨663, 2, 8, 8, 56⟩,
  ⟨663, 4, 8, 6, 56⟩,
  ⟨663, 5, 8, 8, 90⟩,
  ⟨663, 16, 8, 6, 56⟩,
  ⟨663, 18, 8, 8, 90⟩,
  ⟨663, 20, 8, 8, 90⟩,
  ⟨663, 128, 8, 8, 56⟩,
  ⟨663, 129, 8, 10, 88⟩,
  ⟨663, 130, 8, 10, 88⟩,
  ⟨663, 132, 8, 8, 90⟩,
  ⟨663, 133, 8, 10, 106⟩,
  ⟨663, 144, 8, 8, 90⟩,
  ⟨663, 146, 8, 10, 106⟩,
  ⟨663, 148, 8, 10, 108⟩,
  ⟨663, 512, 8, 8, 56⟩,
  ⟨663, 513, 8, 10, 88⟩,
  ⟨663, 514, 8, 10, 88⟩,
  ⟨663, 516, 8, 8, 90⟩,
  ⟨663, 517, 8, 10, 106⟩,
  ⟨663, 528, 8, 8, 90⟩,
  ⟨663, 530, 8, 10, 106⟩,
  ⟨663, 532, 8, 10, 108⟩,
  ⟨663, 640, 8, 10, 88⟩,
  ⟨663, 641, 6, 10, 100⟩,
  ⟨663, 642, 6, 10, 100⟩,
  ⟨663, 644, 8, 10, 106⟩,
  ⟨663, 645, 6, 10, 102⟩,
  ⟨663, 656, 8, 10, 106⟩,
  ⟨663, 658, 6, 10, 102⟩,
  ⟨663, 660, 8, 10, 108⟩]

theorem erdos1011PriceS10A5L5Range661Keys : erdos1011PriceS10A5L5Range661Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range661Domain 661 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range661Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range661Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range661 {R J : Nat}
    (hR : 661 ≤ R ∧ R < 664) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range661Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range661Keys erdos1011PriceS10A5L5Range661Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range661
