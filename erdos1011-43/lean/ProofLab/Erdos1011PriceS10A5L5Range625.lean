import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range625Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range625Table : List Erdos1011PriceWitness := [
  ⟨625, 1, 8, 8, 46⟩,
  ⟨625, 16, 8, 8, 46⟩,
  ⟨625, 32, 8, 8, 46⟩,
  ⟨625, 33, 8, 10, 72⟩,
  ⟨625, 48, 8, 10, 72⟩,
  ⟨625, 64, 8, 8, 46⟩,
  ⟨625, 65, 8, 10, 72⟩,
  ⟨625, 80, 8, 10, 72⟩,
  ⟨625, 96, 8, 10, 70⟩,
  ⟨625, 97, 8, 10, 80⟩,
  ⟨625, 112, 8, 10, 80⟩,
  ⟨625, 512, 8, 8, 46⟩,
  ⟨625, 513, 8, 10, 72⟩,
  ⟨625, 528, 8, 10, 72⟩,
  ⟨625, 544, 8, 10, 70⟩,
  ⟨625, 545, 8, 10, 80⟩,
  ⟨625, 560, 8, 10, 80⟩,
  ⟨625, 576, 8, 10, 70⟩,
  ⟨625, 577, 8, 10, 80⟩,
  ⟨625, 592, 8, 10, 80⟩,
  ⟨625, 608, 6, 10, 74⟩,
  ⟨625, 609, 6, 10, 68⟩,
  ⟨625, 624, 6, 10, 68⟩,
  ⟨626, 2, 10, 6, 48⟩,
  ⟨626, 16, 10, 6, 48⟩,
  ⟨626, 18, 8, 8, 76⟩,
  ⟨626, 32, 8, 10, 50⟩,
  ⟨626, 34, 8, 10, 76⟩,
  ⟨626, 48, 8, 10, 76⟩,
  ⟨626, 50, 8, 10, 86⟩,
  ⟨626, 64, 8, 10, 50⟩,
  ⟨626, 66, 8, 10, 76⟩,
  ⟨626, 80, 8, 10, 76⟩,
  ⟨626, 82, 8, 10, 86⟩,
  ⟨626, 96, 8, 10, 72⟩,
  ⟨626, 98, 8, 10, 82⟩,
  ⟨626, 112, 8, 10, 82⟩,
  ⟨626, 114, 8, 10, 76⟩,
  ⟨626, 512, 8, 10, 50⟩,
  ⟨626, 514, 8, 10, 76⟩,
  ⟨626, 528, 8, 10, 76⟩,
  ⟨626, 530, 8, 10, 86⟩,
  ⟨626, 544, 8, 10, 72⟩,
  ⟨626, 546, 8, 10, 82⟩,
  ⟨626, 560, 8, 10, 82⟩,
  ⟨626, 562, 8, 10, 76⟩,
  ⟨626, 576, 8, 10, 72⟩,
  ⟨626, 578, 8, 10, 82⟩,
  ⟨626, 592, 8, 10, 82⟩,
  ⟨626, 594, 8, 10, 76⟩,
  ⟨626, 608, 6, 10, 70⟩,
  ⟨626, 610, 4, 10, 66⟩,
  ⟨626, 624, 4, 10, 66⟩,
  ⟨626, 626, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L5Range625Keys : erdos1011PriceS10A5L5Range625Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range625Domain 625 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range625Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range625Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range625 {R J : Nat}
    (hR : 625 ≤ R ∧ R < 627) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range625Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range625Keys erdos1011PriceS10A5L5Range625Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range625
