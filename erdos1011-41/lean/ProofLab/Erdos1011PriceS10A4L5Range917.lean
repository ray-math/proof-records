import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range917Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range917Table : List Erdos1011PriceWitness := [
  ⟨917, 1, 8, 6, 48⟩,
  ⟨917, 4, 8, 4, 46⟩,
  ⟨917, 5, 8, 6, 80⟩,
  ⟨917, 16, 8, 6, 48⟩,
  ⟨917, 20, 8, 6, 80⟩,
  ⟨917, 128, 8, 8, 48⟩,
  ⟨917, 129, 8, 8, 80⟩,
  ⟨917, 132, 8, 8, 80⟩,
  ⟨917, 133, 6, 8, 96⟩,
  ⟨917, 144, 8, 8, 80⟩,
  ⟨917, 148, 6, 8, 96⟩,
  ⟨917, 256, 8, 8, 48⟩,
  ⟨917, 257, 8, 8, 80⟩,
  ⟨917, 260, 8, 8, 80⟩,
  ⟨917, 261, 6, 8, 96⟩,
  ⟨917, 272, 8, 8, 80⟩,
  ⟨917, 276, 6, 8, 96⟩,
  ⟨917, 384, 6, 8, 76⟩,
  ⟨917, 385, 6, 8, 88⟩,
  ⟨917, 388, 6, 8, 90⟩,
  ⟨917, 389, 6, 8, 90⟩,
  ⟨917, 400, 6, 8, 88⟩,
  ⟨917, 404, 6, 8, 90⟩,
  ⟨917, 512, 8, 8, 48⟩,
  ⟨917, 513, 8, 8, 80⟩,
  ⟨917, 516, 8, 8, 80⟩,
  ⟨917, 517, 6, 8, 96⟩,
  ⟨917, 528, 8, 8, 80⟩,
  ⟨917, 532, 6, 8, 96⟩,
  ⟨917, 640, 6, 8, 76⟩,
  ⟨917, 641, 6, 8, 88⟩,
  ⟨917, 644, 6, 8, 90⟩,
  ⟨917, 645, 6, 8, 90⟩,
  ⟨917, 656, 6, 8, 88⟩,
  ⟨917, 660, 6, 8, 90⟩,
  ⟨917, 768, 6, 8, 76⟩,
  ⟨917, 769, 6, 8, 88⟩,
  ⟨917, 772, 6, 8, 90⟩,
  ⟨917, 773, 6, 8, 90⟩,
  ⟨917, 784, 6, 8, 88⟩,
  ⟨917, 788, 6, 8, 90⟩,
  ⟨917, 896, 4, 8, 82⟩,
  ⟨917, 897, 4, 8, 76⟩,
  ⟨917, 900, 4, 8, 84⟩,
  ⟨917, 912, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range917Keys : erdos1011PriceS10A4L5Range917Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range917Domain 917 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range917Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range917Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range917 {R J : Nat}
    (hR : 917 ≤ R ∧ R < 918) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range917Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range917Keys erdos1011PriceS10A4L5Range917Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range917
