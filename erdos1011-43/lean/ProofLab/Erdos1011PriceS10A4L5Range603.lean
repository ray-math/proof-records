import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range603Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range603Table : List Erdos1011PriceWitness := [
  ⟨603, 1, 8, 8, 48⟩,
  ⟨603, 2, 8, 6, 48⟩,
  ⟨603, 8, 8, 6, 48⟩,
  ⟨603, 9, 8, 8, 80⟩,
  ⟨603, 10, 8, 8, 80⟩,
  ⟨603, 16, 8, 8, 48⟩,
  ⟨603, 18, 8, 8, 80⟩,
  ⟨603, 64, 8, 8, 48⟩,
  ⟨603, 65, 8, 8, 80⟩,
  ⟨603, 66, 8, 8, 80⟩,
  ⟨603, 72, 8, 8, 80⟩,
  ⟨603, 73, 6, 8, 96⟩,
  ⟨603, 74, 8, 8, 96⟩,
  ⟨603, 80, 8, 8, 80⟩,
  ⟨603, 82, 6, 8, 96⟩,
  ⟨603, 512, 8, 8, 48⟩,
  ⟨603, 513, 8, 8, 80⟩,
  ⟨603, 514, 8, 8, 80⟩,
  ⟨603, 520, 8, 8, 80⟩,
  ⟨603, 521, 6, 8, 96⟩,
  ⟨603, 522, 8, 8, 96⟩,
  ⟨603, 528, 8, 8, 80⟩,
  ⟨603, 530, 6, 8, 96⟩,
  ⟨603, 576, 8, 8, 80⟩,
  ⟨603, 577, 6, 8, 90⟩,
  ⟨603, 578, 6, 8, 96⟩,
  ⟨603, 584, 6, 8, 96⟩,
  ⟨603, 585, 6, 8, 90⟩,
  ⟨603, 586, 6, 8, 96⟩,
  ⟨603, 592, 6, 8, 90⟩,
  ⟨603, 594, 6, 8, 90⟩,
  ⟨604, 4, 8, 8, 40⟩,
  ⟨604, 8, 8, 8, 40⟩,
  ⟨604, 16, 8, 8, 40⟩,
  ⟨604, 20, 8, 8, 64⟩,
  ⟨604, 64, 8, 8, 40⟩,
  ⟨604, 68, 8, 8, 64⟩,
  ⟨604, 72, 8, 8, 64⟩,
  ⟨604, 80, 8, 8, 64⟩,
  ⟨604, 84, 8, 8, 72⟩,
  ⟨604, 512, 8, 8, 40⟩,
  ⟨604, 516, 8, 8, 64⟩,
  ⟨604, 520, 8, 8, 64⟩,
  ⟨604, 528, 8, 8, 64⟩,
  ⟨604, 532, 8, 8, 72⟩,
  ⟨604, 576, 8, 8, 64⟩,
  ⟨604, 580, 8, 8, 72⟩,
  ⟨604, 584, 8, 8, 72⟩,
  ⟨604, 592, 8, 8, 72⟩,
  ⟨604, 596, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range603Keys : erdos1011PriceS10A4L5Range603Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range603Domain 603 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range603Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range603Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range603 {R J : Nat}
    (hR : 603 ≤ R ∧ R < 605) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range603Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range603Keys erdos1011PriceS10A4L5Range603Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range603
