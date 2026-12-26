import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range603Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range603Table : List Erdos1011PriceWitness := [
  ⟨603, 1, 8, 8, 56⟩,
  ⟨603, 2, 8, 6, 56⟩,
  ⟨603, 8, 8, 6, 56⟩,
  ⟨603, 9, 8, 8, 90⟩,
  ⟨603, 10, 8, 8, 90⟩,
  ⟨603, 16, 8, 8, 56⟩,
  ⟨603, 18, 8, 8, 90⟩,
  ⟨603, 64, 8, 8, 56⟩,
  ⟨603, 65, 8, 10, 88⟩,
  ⟨603, 66, 8, 8, 90⟩,
  ⟨603, 72, 8, 8, 90⟩,
  ⟨603, 73, 8, 10, 106⟩,
  ⟨603, 74, 8, 10, 108⟩,
  ⟨603, 80, 8, 10, 88⟩,
  ⟨603, 82, 8, 10, 106⟩,
  ⟨603, 512, 8, 8, 56⟩,
  ⟨603, 513, 8, 10, 88⟩,
  ⟨603, 514, 8, 8, 90⟩,
  ⟨603, 520, 8, 8, 90⟩,
  ⟨603, 521, 8, 10, 106⟩,
  ⟨603, 522, 8, 10, 108⟩,
  ⟨603, 528, 8, 10, 88⟩,
  ⟨603, 530, 8, 10, 106⟩,
  ⟨603, 576, 8, 10, 88⟩,
  ⟨603, 577, 6, 10, 100⟩,
  ⟨603, 578, 8, 10, 106⟩,
  ⟨603, 584, 8, 10, 106⟩,
  ⟨603, 585, 6, 10, 102⟩,
  ⟨603, 586, 8, 10, 108⟩,
  ⟨603, 592, 6, 10, 100⟩,
  ⟨603, 594, 6, 10, 102⟩,
  ⟨604, 4, 10, 8, 50⟩,
  ⟨604, 8, 10, 10, 50⟩,
  ⟨604, 16, 10, 8, 50⟩,
  ⟨604, 20, 8, 10, 80⟩,
  ⟨604, 64, 10, 10, 50⟩,
  ⟨604, 68, 8, 10, 78⟩,
  ⟨604, 72, 8, 10, 76⟩,
  ⟨604, 80, 8, 10, 78⟩,
  ⟨604, 84, 8, 10, 86⟩,
  ⟨604, 512, 10, 10, 50⟩,
  ⟨604, 516, 8, 10, 78⟩,
  ⟨604, 520, 8, 10, 76⟩,
  ⟨604, 528, 8, 10, 78⟩,
  ⟨604, 532, 8, 10, 86⟩,
  ⟨604, 576, 8, 10, 76⟩,
  ⟨604, 580, 8, 10, 84⟩,
  ⟨604, 584, 8, 10, 82⟩,
  ⟨604, 592, 8, 10, 84⟩,
  ⟨604, 596, 8, 10, 76⟩]

theorem erdos1011PriceS10A5L5Range603Keys : erdos1011PriceS10A5L5Range603Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range603Domain 603 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range603Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range603Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range603 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range603Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range603Keys erdos1011PriceS10A5L5Range603Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range603
