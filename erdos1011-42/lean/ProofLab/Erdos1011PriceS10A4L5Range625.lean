import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range625Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range625Table : List Erdos1011PriceWitness := [
  ⟨625, 1, 8, 8, 40⟩,
  ⟨625, 16, 8, 8, 40⟩,
  ⟨625, 32, 8, 8, 40⟩,
  ⟨625, 33, 8, 8, 64⟩,
  ⟨625, 48, 8, 8, 64⟩,
  ⟨625, 64, 8, 8, 40⟩,
  ⟨625, 65, 8, 8, 64⟩,
  ⟨625, 80, 8, 8, 64⟩,
  ⟨625, 96, 8, 8, 64⟩,
  ⟨625, 97, 8, 8, 72⟩,
  ⟨625, 112, 8, 8, 72⟩,
  ⟨625, 512, 8, 8, 40⟩,
  ⟨625, 513, 8, 8, 64⟩,
  ⟨625, 528, 8, 8, 64⟩,
  ⟨625, 544, 8, 8, 64⟩,
  ⟨625, 545, 8, 8, 72⟩,
  ⟨625, 560, 8, 8, 72⟩,
  ⟨625, 576, 8, 8, 64⟩,
  ⟨625, 577, 8, 8, 72⟩,
  ⟨625, 592, 8, 8, 72⟩,
  ⟨625, 608, 6, 8, 68⟩,
  ⟨625, 609, 6, 8, 60⟩,
  ⟨625, 624, 6, 8, 60⟩,
  ⟨626, 2, 8, 6, 40⟩,
  ⟨626, 16, 8, 6, 40⟩,
  ⟨626, 18, 8, 8, 64⟩,
  ⟨626, 32, 8, 8, 40⟩,
  ⟨626, 34, 8, 8, 64⟩,
  ⟨626, 48, 8, 8, 64⟩,
  ⟨626, 50, 8, 8, 72⟩,
  ⟨626, 64, 8, 8, 40⟩,
  ⟨626, 66, 8, 8, 64⟩,
  ⟨626, 80, 8, 8, 64⟩,
  ⟨626, 82, 8, 8, 72⟩,
  ⟨626, 96, 8, 8, 64⟩,
  ⟨626, 98, 8, 8, 72⟩,
  ⟨626, 112, 8, 8, 72⟩,
  ⟨626, 114, 8, 8, 64⟩,
  ⟨626, 512, 8, 8, 40⟩,
  ⟨626, 514, 8, 8, 64⟩,
  ⟨626, 528, 8, 8, 64⟩,
  ⟨626, 530, 8, 8, 72⟩,
  ⟨626, 544, 8, 8, 64⟩,
  ⟨626, 546, 8, 8, 72⟩,
  ⟨626, 560, 8, 8, 72⟩,
  ⟨626, 562, 8, 8, 64⟩,
  ⟨626, 576, 8, 8, 64⟩,
  ⟨626, 578, 8, 8, 72⟩,
  ⟨626, 592, 8, 8, 72⟩,
  ⟨626, 594, 8, 8, 64⟩,
  ⟨626, 608, 6, 8, 64⟩,
  ⟨626, 610, 4, 8, 58⟩,
  ⟨626, 624, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range625Keys : erdos1011PriceS10A4L5Range625Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range625Domain 625 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range625Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range625Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range625 {R J : Nat}
    (hR : 625 ≤ R ∧ R < 627) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range625Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range625Keys erdos1011PriceS10A4L5Range625Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range625
