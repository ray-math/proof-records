import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range948Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range948Table : List Erdos1011PriceWitness := [
  ⟨948, 4, 8, 4, 46⟩,
  ⟨948, 16, 8, 4, 46⟩,
  ⟨948, 20, 6, 6, 76⟩,
  ⟨948, 32, 8, 8, 48⟩,
  ⟨948, 36, 6, 8, 76⟩,
  ⟨948, 48, 6, 8, 76⟩,
  ⟨948, 52, 6, 8, 90⟩,
  ⟨948, 128, 8, 8, 48⟩,
  ⟨948, 132, 6, 8, 76⟩,
  ⟨948, 144, 6, 8, 76⟩,
  ⟨948, 148, 6, 8, 90⟩,
  ⟨948, 160, 6, 8, 72⟩,
  ⟨948, 164, 6, 8, 86⟩,
  ⟨948, 176, 6, 8, 86⟩,
  ⟨948, 180, 6, 8, 88⟩,
  ⟨948, 256, 8, 8, 48⟩,
  ⟨948, 260, 6, 8, 76⟩,
  ⟨948, 272, 6, 8, 76⟩,
  ⟨948, 276, 6, 8, 90⟩,
  ⟨948, 288, 6, 8, 72⟩,
  ⟨948, 292, 6, 8, 86⟩,
  ⟨948, 304, 6, 8, 86⟩,
  ⟨948, 308, 6, 8, 88⟩,
  ⟨948, 384, 6, 8, 72⟩,
  ⟨948, 388, 6, 8, 86⟩,
  ⟨948, 400, 6, 8, 86⟩,
  ⟨948, 404, 6, 8, 88⟩,
  ⟨948, 416, 4, 8, 82⟩,
  ⟨948, 420, 4, 8, 84⟩,
  ⟨948, 432, 4, 8, 84⟩,
  ⟨948, 512, 8, 8, 48⟩,
  ⟨948, 516, 6, 8, 76⟩,
  ⟨948, 528, 6, 8, 76⟩,
  ⟨948, 532, 6, 8, 90⟩,
  ⟨948, 544, 6, 8, 72⟩,
  ⟨948, 548, 6, 8, 86⟩,
  ⟨948, 560, 6, 8, 86⟩,
  ⟨948, 564, 6, 8, 88⟩,
  ⟨948, 640, 6, 8, 72⟩,
  ⟨948, 644, 6, 8, 86⟩,
  ⟨948, 656, 6, 8, 86⟩,
  ⟨948, 660, 6, 8, 88⟩,
  ⟨948, 672, 4, 8, 82⟩,
  ⟨948, 676, 4, 8, 84⟩,
  ⟨948, 688, 4, 8, 84⟩,
  ⟨948, 768, 6, 8, 72⟩,
  ⟨948, 772, 6, 8, 86⟩,
  ⟨948, 784, 6, 8, 86⟩,
  ⟨948, 788, 6, 8, 88⟩,
  ⟨948, 800, 4, 8, 82⟩,
  ⟨948, 804, 4, 8, 84⟩,
  ⟨948, 816, 4, 8, 84⟩,
  ⟨948, 896, 4, 8, 82⟩,
  ⟨948, 900, 4, 8, 84⟩,
  ⟨948, 912, 4, 8, 84⟩,
  ⟨948, 928, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range948Keys : erdos1011PriceS10A4L5Range948Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range948Domain 948 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range948Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range948Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range948 {R J : Nat}
    (hR : 948 ≤ R ∧ R < 949) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range948Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range948Keys erdos1011PriceS10A4L5Range948Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range948
