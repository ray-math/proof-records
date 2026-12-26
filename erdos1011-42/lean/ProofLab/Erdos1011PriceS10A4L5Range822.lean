import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range822Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range822Table : List Erdos1011PriceWitness := [
  ⟨822, 2, 8, 6, 48⟩,
  ⟨822, 4, 8, 6, 48⟩,
  ⟨822, 16, 8, 4, 46⟩,
  ⟨822, 18, 8, 6, 80⟩,
  ⟨822, 20, 8, 6, 80⟩,
  ⟨822, 32, 8, 8, 48⟩,
  ⟨822, 34, 8, 8, 80⟩,
  ⟨822, 36, 8, 8, 80⟩,
  ⟨822, 48, 8, 8, 80⟩,
  ⟨822, 50, 6, 8, 96⟩,
  ⟨822, 52, 6, 8, 96⟩,
  ⟨822, 256, 8, 8, 48⟩,
  ⟨822, 258, 8, 8, 80⟩,
  ⟨822, 260, 8, 8, 80⟩,
  ⟨822, 272, 8, 8, 80⟩,
  ⟨822, 274, 6, 8, 96⟩,
  ⟨822, 276, 6, 8, 96⟩,
  ⟨822, 288, 6, 8, 76⟩,
  ⟨822, 290, 6, 8, 88⟩,
  ⟨822, 292, 6, 8, 88⟩,
  ⟨822, 304, 6, 8, 90⟩,
  ⟨822, 306, 6, 8, 90⟩,
  ⟨822, 308, 6, 8, 90⟩,
  ⟨822, 512, 8, 8, 48⟩,
  ⟨822, 514, 8, 8, 80⟩,
  ⟨822, 516, 8, 8, 80⟩,
  ⟨822, 528, 8, 8, 80⟩,
  ⟨822, 530, 6, 8, 96⟩,
  ⟨822, 532, 6, 8, 96⟩,
  ⟨822, 544, 6, 8, 76⟩,
  ⟨822, 546, 6, 8, 88⟩,
  ⟨822, 548, 6, 8, 88⟩,
  ⟨822, 560, 6, 8, 90⟩,
  ⟨822, 562, 6, 8, 90⟩,
  ⟨822, 564, 6, 8, 90⟩,
  ⟨822, 768, 6, 8, 76⟩,
  ⟨822, 770, 6, 8, 88⟩,
  ⟨822, 772, 6, 8, 88⟩,
  ⟨822, 784, 6, 8, 90⟩,
  ⟨822, 786, 6, 8, 90⟩,
  ⟨822, 788, 6, 8, 90⟩,
  ⟨822, 800, 4, 8, 82⟩,
  ⟨822, 802, 4, 8, 76⟩,
  ⟨822, 804, 4, 8, 76⟩,
  ⟨822, 816, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range822Keys : erdos1011PriceS10A4L5Range822Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range822Domain 822 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range822Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range822Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range822 {R J : Nat}
    (hR : 822 ≤ R ∧ R < 823) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range822Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range822Keys erdos1011PriceS10A4L5Range822Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range822
