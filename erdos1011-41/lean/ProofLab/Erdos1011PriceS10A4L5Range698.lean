import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range698Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range698Table : List Erdos1011PriceWitness := [
  ⟨698, 2, 8, 4, 46⟩,
  ⟨698, 8, 8, 6, 48⟩,
  ⟨698, 10, 8, 6, 80⟩,
  ⟨698, 16, 8, 6, 48⟩,
  ⟨698, 18, 8, 6, 80⟩,
  ⟨698, 32, 8, 8, 48⟩,
  ⟨698, 34, 8, 8, 80⟩,
  ⟨698, 40, 8, 8, 80⟩,
  ⟨698, 42, 6, 8, 96⟩,
  ⟨698, 48, 8, 8, 80⟩,
  ⟨698, 50, 6, 8, 96⟩,
  ⟨698, 128, 8, 8, 48⟩,
  ⟨698, 130, 8, 8, 80⟩,
  ⟨698, 136, 8, 8, 80⟩,
  ⟨698, 138, 6, 8, 96⟩,
  ⟨698, 144, 8, 8, 80⟩,
  ⟨698, 146, 6, 8, 96⟩,
  ⟨698, 160, 6, 8, 76⟩,
  ⟨698, 162, 6, 8, 90⟩,
  ⟨698, 168, 6, 8, 88⟩,
  ⟨698, 170, 6, 8, 90⟩,
  ⟨698, 176, 6, 8, 88⟩,
  ⟨698, 178, 6, 8, 90⟩,
  ⟨698, 512, 8, 8, 48⟩,
  ⟨698, 514, 8, 8, 80⟩,
  ⟨698, 520, 8, 8, 80⟩,
  ⟨698, 522, 6, 8, 96⟩,
  ⟨698, 528, 8, 8, 80⟩,
  ⟨698, 530, 6, 8, 96⟩,
  ⟨698, 544, 6, 8, 76⟩,
  ⟨698, 546, 6, 8, 90⟩,
  ⟨698, 552, 6, 8, 88⟩,
  ⟨698, 554, 6, 8, 90⟩,
  ⟨698, 560, 6, 8, 88⟩,
  ⟨698, 562, 6, 8, 90⟩,
  ⟨698, 640, 6, 8, 76⟩,
  ⟨698, 642, 6, 8, 90⟩,
  ⟨698, 648, 6, 8, 88⟩,
  ⟨698, 650, 6, 8, 90⟩,
  ⟨698, 656, 6, 8, 88⟩,
  ⟨698, 658, 6, 8, 90⟩,
  ⟨698, 672, 4, 8, 82⟩,
  ⟨698, 674, 4, 8, 84⟩,
  ⟨698, 680, 4, 8, 76⟩,
  ⟨698, 688, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range698Keys : erdos1011PriceS10A4L5Range698Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range698Domain 698 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range698Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range698Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range698 {R J : Nat}
    (hR : 698 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range698Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range698Keys erdos1011PriceS10A4L5Range698Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range698
