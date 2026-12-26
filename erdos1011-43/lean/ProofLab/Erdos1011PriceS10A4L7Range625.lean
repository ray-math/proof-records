import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range625Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range625Table : List Erdos1011PriceWitness := [
  ⟨625, 1, 8, 8, 40⟩,
  ⟨625, 16, 8, 8, 40⟩,
  ⟨625, 17, 8, 8, 64⟩,
  ⟨625, 32, 8, 8, 40⟩,
  ⟨625, 33, 8, 8, 64⟩,
  ⟨625, 64, 8, 8, 40⟩,
  ⟨625, 80, 8, 8, 64⟩,
  ⟨625, 512, 8, 8, 40⟩,
  ⟨625, 513, 8, 8, 64⟩,
  ⟨625, 528, 8, 8, 64⟩,
  ⟨625, 529, 8, 8, 72⟩,
  ⟨625, 544, 8, 8, 64⟩,
  ⟨625, 545, 8, 8, 72⟩,
  ⟨625, 576, 8, 8, 64⟩,
  ⟨625, 592, 8, 8, 72⟩,
  ⟨626, 2, 8, 6, 40⟩,
  ⟨626, 16, 8, 8, 40⟩,
  ⟨626, 18, 8, 8, 64⟩,
  ⟨626, 32, 8, 8, 40⟩,
  ⟨626, 34, 8, 8, 64⟩,
  ⟨626, 64, 8, 8, 40⟩,
  ⟨626, 66, 8, 8, 64⟩,
  ⟨626, 80, 8, 8, 64⟩,
  ⟨626, 82, 8, 8, 72⟩,
  ⟨626, 512, 8, 8, 40⟩,
  ⟨626, 514, 8, 8, 64⟩,
  ⟨626, 528, 8, 8, 64⟩,
  ⟨626, 530, 8, 8, 72⟩,
  ⟨626, 544, 8, 8, 64⟩,
  ⟨626, 546, 6, 8, 72⟩,
  ⟨626, 576, 8, 8, 64⟩,
  ⟨626, 578, 8, 8, 72⟩,
  ⟨626, 592, 8, 8, 72⟩,
  ⟨626, 594, 8, 8, 64⟩,
  ⟨627, 1, 8, 8, 48⟩,
  ⟨627, 2, 8, 6, 48⟩,
  ⟨627, 16, 8, 6, 48⟩,
  ⟨627, 17, 6, 8, 78⟩,
  ⟨627, 18, 6, 8, 80⟩,
  ⟨627, 32, 8, 8, 48⟩,
  ⟨627, 33, 6, 8, 76⟩,
  ⟨627, 34, 6, 8, 78⟩,
  ⟨627, 64, 8, 8, 48⟩,
  ⟨627, 66, 6, 8, 78⟩,
  ⟨627, 80, 6, 8, 78⟩,
  ⟨627, 82, 6, 8, 90⟩,
  ⟨627, 512, 8, 8, 48⟩,
  ⟨627, 513, 6, 8, 76⟩,
  ⟨627, 514, 6, 8, 78⟩,
  ⟨627, 528, 6, 8, 78⟩,
  ⟨627, 529, 6, 8, 88⟩,
  ⟨627, 530, 6, 8, 90⟩,
  ⟨627, 544, 6, 8, 76⟩,
  ⟨627, 545, 6, 8, 86⟩,
  ⟨627, 546, 6, 8, 88⟩,
  ⟨627, 576, 6, 8, 76⟩,
  ⟨627, 578, 6, 8, 88⟩,
  ⟨627, 592, 6, 8, 88⟩,
  ⟨627, 594, 6, 8, 88⟩,
  ⟨628, 4, 8, 6, 40⟩,
  ⟨628, 16, 8, 8, 40⟩,
  ⟨628, 20, 8, 8, 64⟩,
  ⟨628, 32, 8, 8, 40⟩,
  ⟨628, 36, 8, 8, 64⟩,
  ⟨628, 64, 8, 8, 40⟩,
  ⟨628, 68, 8, 8, 64⟩,
  ⟨628, 80, 8, 8, 64⟩,
  ⟨628, 84, 8, 8, 72⟩,
  ⟨628, 512, 8, 8, 40⟩,
  ⟨628, 516, 8, 8, 64⟩,
  ⟨628, 528, 8, 8, 64⟩,
  ⟨628, 532, 8, 8, 72⟩,
  ⟨628, 544, 8, 8, 64⟩,
  ⟨628, 548, 6, 8, 72⟩,
  ⟨628, 576, 8, 8, 64⟩,
  ⟨628, 580, 8, 8, 72⟩,
  ⟨628, 592, 8, 8, 72⟩,
  ⟨628, 596, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range625Keys : erdos1011PriceS10A4L7Range625Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range625Domain 625 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range625Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range625Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range625 {R J : Nat}
    (hR : 625 ≤ R ∧ R < 629) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range625Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range625Keys erdos1011PriceS10A4L7Range625Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range625
