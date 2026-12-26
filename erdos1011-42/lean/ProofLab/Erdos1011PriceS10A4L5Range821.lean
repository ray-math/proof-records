import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range821Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range821Table : List Erdos1011PriceWitness := [
  ⟨821, 1, 8, 6, 48⟩,
  ⟨821, 4, 8, 4, 46⟩,
  ⟨821, 5, 8, 6, 80⟩,
  ⟨821, 16, 8, 6, 48⟩,
  ⟨821, 20, 8, 6, 80⟩,
  ⟨821, 32, 8, 8, 48⟩,
  ⟨821, 33, 8, 8, 80⟩,
  ⟨821, 36, 8, 8, 80⟩,
  ⟨821, 37, 6, 8, 96⟩,
  ⟨821, 48, 8, 8, 80⟩,
  ⟨821, 52, 6, 8, 96⟩,
  ⟨821, 256, 8, 8, 48⟩,
  ⟨821, 257, 8, 8, 80⟩,
  ⟨821, 260, 8, 8, 80⟩,
  ⟨821, 261, 6, 8, 96⟩,
  ⟨821, 272, 8, 8, 80⟩,
  ⟨821, 276, 6, 8, 96⟩,
  ⟨821, 288, 6, 8, 76⟩,
  ⟨821, 289, 6, 8, 88⟩,
  ⟨821, 292, 6, 8, 90⟩,
  ⟨821, 293, 6, 8, 90⟩,
  ⟨821, 304, 6, 8, 88⟩,
  ⟨821, 308, 6, 8, 90⟩,
  ⟨821, 512, 8, 8, 48⟩,
  ⟨821, 513, 8, 8, 80⟩,
  ⟨821, 516, 8, 8, 80⟩,
  ⟨821, 517, 6, 8, 96⟩,
  ⟨821, 528, 8, 8, 80⟩,
  ⟨821, 532, 6, 8, 96⟩,
  ⟨821, 544, 6, 8, 76⟩,
  ⟨821, 545, 6, 8, 88⟩,
  ⟨821, 548, 6, 8, 90⟩,
  ⟨821, 549, 6, 8, 90⟩,
  ⟨821, 560, 6, 8, 88⟩,
  ⟨821, 564, 6, 8, 90⟩,
  ⟨821, 768, 6, 8, 76⟩,
  ⟨821, 769, 6, 8, 88⟩,
  ⟨821, 772, 6, 8, 90⟩,
  ⟨821, 773, 6, 8, 90⟩,
  ⟨821, 784, 6, 8, 88⟩,
  ⟨821, 788, 6, 8, 90⟩,
  ⟨821, 800, 4, 8, 82⟩,
  ⟨821, 801, 4, 8, 76⟩,
  ⟨821, 804, 4, 8, 84⟩,
  ⟨821, 816, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range821Keys : erdos1011PriceS10A4L5Range821Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range821Domain 821 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range821Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range821Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range821 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 822) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range821Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range821Keys erdos1011PriceS10A4L5Range821Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range821
