import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range657Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range657Table : List Erdos1011PriceWitness := [
  ⟨657, 1, 10, 10, 40⟩,
  ⟨657, 16, 10, 10, 40⟩,
  ⟨657, 128, 10, 10, 40⟩,
  ⟨657, 129, 10, 10, 60⟩,
  ⟨657, 144, 10, 10, 60⟩,
  ⟨657, 512, 10, 10, 40⟩,
  ⟨657, 513, 10, 10, 60⟩,
  ⟨657, 528, 10, 10, 60⟩,
  ⟨657, 640, 8, 10, 60⟩,
  ⟨657, 641, 8, 10, 58⟩,
  ⟨657, 656, 8, 10, 58⟩,
  ⟨658, 2, 10, 8, 40⟩,
  ⟨658, 16, 10, 8, 40⟩,
  ⟨658, 18, 10, 10, 60⟩,
  ⟨658, 128, 10, 10, 40⟩,
  ⟨658, 130, 10, 10, 60⟩,
  ⟨658, 144, 10, 10, 60⟩,
  ⟨658, 146, 10, 10, 60⟩,
  ⟨658, 512, 10, 10, 40⟩,
  ⟨658, 514, 10, 10, 60⟩,
  ⟨658, 528, 10, 10, 60⟩,
  ⟨658, 530, 10, 10, 60⟩,
  ⟨658, 640, 8, 10, 56⟩,
  ⟨658, 642, 8, 10, 56⟩,
  ⟨658, 656, 8, 10, 56⟩,
  ⟨658, 658, 0, 10, 40⟩,
  ⟨659, 1, 10, 10, 50⟩,
  ⟨659, 2, 10, 8, 50⟩,
  ⟨659, 16, 10, 8, 50⟩,
  ⟨659, 18, 8, 10, 80⟩,
  ⟨659, 128, 10, 10, 50⟩,
  ⟨659, 129, 8, 10, 76⟩,
  ⟨659, 130, 8, 10, 78⟩,
  ⟨659, 144, 8, 10, 78⟩,
  ⟨659, 146, 8, 10, 86⟩,
  ⟨659, 512, 10, 10, 50⟩,
  ⟨659, 513, 8, 10, 76⟩,
  ⟨659, 514, 8, 10, 78⟩,
  ⟨659, 528, 8, 10, 78⟩,
  ⟨659, 530, 8, 10, 86⟩,
  ⟨659, 640, 8, 10, 76⟩,
  ⟨659, 641, 8, 10, 82⟩,
  ⟨659, 642, 8, 10, 84⟩,
  ⟨659, 656, 8, 10, 84⟩,
  ⟨659, 658, 8, 10, 76⟩,
  ⟨660, 4, 10, 8, 40⟩,
  ⟨660, 16, 10, 8, 40⟩,
  ⟨660, 20, 10, 10, 60⟩,
  ⟨660, 128, 10, 10, 40⟩,
  ⟨660, 132, 10, 10, 60⟩,
  ⟨660, 144, 10, 10, 60⟩,
  ⟨660, 148, 10, 10, 60⟩,
  ⟨660, 512, 10, 10, 40⟩,
  ⟨660, 516, 10, 10, 60⟩,
  ⟨660, 528, 10, 10, 60⟩,
  ⟨660, 532, 10, 10, 60⟩,
  ⟨660, 640, 8, 10, 56⟩,
  ⟨660, 644, 8, 10, 56⟩,
  ⟨660, 656, 8, 10, 56⟩,
  ⟨660, 660, 0, 10, 40⟩]

theorem erdos1011PriceS10A5L5Range657Keys : erdos1011PriceS10A5L5Range657Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range657Domain 657 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range657Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range657Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range657 {R J : Nat}
    (hR : 657 ≤ R ∧ R < 661) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range657Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range657Keys erdos1011PriceS10A5L5Range657Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range657
