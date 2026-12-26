import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range593Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range593Table : List Erdos1011PriceWitness := [
  ⟨593, 1, 10, 10, 40⟩,
  ⟨593, 16, 10, 10, 40⟩,
  ⟨593, 64, 10, 10, 40⟩,
  ⟨593, 65, 10, 10, 60⟩,
  ⟨593, 80, 10, 10, 60⟩,
  ⟨593, 512, 10, 10, 40⟩,
  ⟨593, 513, 10, 10, 60⟩,
  ⟨593, 528, 10, 10, 60⟩,
  ⟨593, 576, 8, 10, 60⟩,
  ⟨593, 577, 8, 10, 58⟩,
  ⟨593, 592, 8, 10, 58⟩,
  ⟨594, 2, 10, 8, 40⟩,
  ⟨594, 16, 10, 8, 40⟩,
  ⟨594, 18, 10, 10, 60⟩,
  ⟨594, 64, 10, 10, 40⟩,
  ⟨594, 66, 10, 10, 60⟩,
  ⟨594, 80, 10, 10, 60⟩,
  ⟨594, 82, 10, 10, 60⟩,
  ⟨594, 512, 10, 10, 40⟩,
  ⟨594, 514, 10, 10, 60⟩,
  ⟨594, 528, 10, 10, 60⟩,
  ⟨594, 530, 10, 10, 60⟩,
  ⟨594, 576, 8, 10, 56⟩,
  ⟨594, 578, 8, 10, 56⟩,
  ⟨594, 592, 8, 10, 56⟩,
  ⟨594, 594, 0, 10, 40⟩,
  ⟨595, 1, 10, 10, 50⟩,
  ⟨595, 2, 10, 8, 50⟩,
  ⟨595, 16, 10, 8, 50⟩,
  ⟨595, 18, 8, 10, 80⟩,
  ⟨595, 64, 10, 10, 50⟩,
  ⟨595, 65, 8, 10, 76⟩,
  ⟨595, 66, 8, 10, 78⟩,
  ⟨595, 80, 8, 10, 78⟩,
  ⟨595, 82, 8, 10, 86⟩,
  ⟨595, 512, 10, 10, 50⟩,
  ⟨595, 513, 8, 10, 76⟩,
  ⟨595, 514, 8, 10, 78⟩,
  ⟨595, 528, 8, 10, 78⟩,
  ⟨595, 530, 8, 10, 86⟩,
  ⟨595, 576, 8, 10, 76⟩,
  ⟨595, 577, 8, 10, 82⟩,
  ⟨595, 578, 8, 10, 84⟩,
  ⟨595, 592, 8, 10, 84⟩,
  ⟨595, 594, 8, 10, 76⟩,
  ⟨596, 4, 10, 8, 40⟩,
  ⟨596, 16, 10, 8, 40⟩,
  ⟨596, 20, 10, 10, 60⟩,
  ⟨596, 64, 10, 10, 40⟩,
  ⟨596, 68, 10, 10, 60⟩,
  ⟨596, 80, 10, 10, 60⟩,
  ⟨596, 84, 10, 10, 60⟩,
  ⟨596, 512, 10, 10, 40⟩,
  ⟨596, 516, 10, 10, 60⟩,
  ⟨596, 528, 10, 10, 60⟩,
  ⟨596, 532, 10, 10, 60⟩,
  ⟨596, 576, 8, 10, 56⟩,
  ⟨596, 580, 8, 10, 56⟩,
  ⟨596, 592, 8, 10, 56⟩,
  ⟨596, 596, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range593Keys : erdos1011PriceS10A5L5Range593Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range593Domain 593 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range593Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range593Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range593 {R J : Nat}
    (hR : 593 ≤ R ∧ R < 597) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range593Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range593Keys erdos1011PriceS10A5L5Range593Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range593
