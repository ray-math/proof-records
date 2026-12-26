import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range600Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range600Table : List Erdos1011PriceWitness := [
  ⟨600, 8, 8, 8, 32⟩,
  ⟨600, 16, 8, 8, 32⟩,
  ⟨600, 64, 8, 8, 32⟩,
  ⟨600, 72, 8, 8, 48⟩,
  ⟨600, 80, 8, 8, 48⟩,
  ⟨600, 512, 8, 8, 32⟩,
  ⟨600, 520, 8, 8, 48⟩,
  ⟨600, 528, 8, 8, 48⟩,
  ⟨600, 576, 8, 8, 48⟩,
  ⟨600, 584, 8, 8, 48⟩,
  ⟨600, 592, 8, 8, 48⟩,
  ⟨601, 1, 8, 8, 40⟩,
  ⟨601, 8, 8, 8, 40⟩,
  ⟨601, 9, 8, 8, 64⟩,
  ⟨601, 16, 8, 8, 40⟩,
  ⟨601, 64, 8, 8, 40⟩,
  ⟨601, 65, 8, 8, 64⟩,
  ⟨601, 72, 8, 8, 64⟩,
  ⟨601, 73, 8, 8, 72⟩,
  ⟨601, 80, 8, 8, 64⟩,
  ⟨601, 512, 8, 8, 40⟩,
  ⟨601, 513, 8, 8, 64⟩,
  ⟨601, 520, 8, 8, 64⟩,
  ⟨601, 521, 8, 8, 72⟩,
  ⟨601, 528, 8, 8, 64⟩,
  ⟨601, 576, 8, 8, 64⟩,
  ⟨601, 577, 8, 8, 72⟩,
  ⟨601, 584, 8, 8, 72⟩,
  ⟨601, 585, 8, 8, 64⟩,
  ⟨601, 592, 8, 8, 72⟩,
  ⟨602, 2, 8, 6, 40⟩,
  ⟨602, 8, 8, 8, 40⟩,
  ⟨602, 10, 8, 8, 64⟩,
  ⟨602, 16, 8, 8, 40⟩,
  ⟨602, 18, 8, 8, 64⟩,
  ⟨602, 64, 8, 8, 40⟩,
  ⟨602, 66, 8, 8, 64⟩,
  ⟨602, 72, 8, 8, 64⟩,
  ⟨602, 74, 8, 8, 72⟩,
  ⟨602, 80, 8, 8, 64⟩,
  ⟨602, 82, 8, 8, 72⟩,
  ⟨602, 512, 8, 8, 40⟩,
  ⟨602, 514, 8, 8, 64⟩,
  ⟨602, 520, 8, 8, 64⟩,
  ⟨602, 522, 8, 8, 72⟩,
  ⟨602, 528, 8, 8, 64⟩,
  ⟨602, 530, 8, 8, 72⟩,
  ⟨602, 576, 8, 8, 64⟩,
  ⟨602, 578, 8, 8, 72⟩,
  ⟨602, 584, 6, 8, 70⟩,
  ⟨602, 586, 6, 8, 64⟩,
  ⟨602, 592, 6, 8, 70⟩,
  ⟨602, 594, 6, 8, 64⟩]

theorem erdos1011PriceS10A4L5Range600Keys : erdos1011PriceS10A4L5Range600Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range600Domain 600 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range600Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range600Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range600 {R J : Nat}
    (hR : 600 ≤ R ∧ R < 603) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range600Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range600Keys erdos1011PriceS10A4L5Range600Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range600
