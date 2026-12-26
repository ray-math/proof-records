import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range933Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range933Table : List Erdos1011PriceWitness := [
  ⟨933, 1, 8, 4, 46⟩,
  ⟨933, 4, 8, 4, 46⟩,
  ⟨933, 5, 6, 6, 76⟩,
  ⟨933, 32, 8, 8, 48⟩,
  ⟨933, 33, 6, 8, 76⟩,
  ⟨933, 36, 6, 8, 76⟩,
  ⟨933, 37, 6, 8, 90⟩,
  ⟨933, 128, 8, 8, 48⟩,
  ⟨933, 129, 6, 8, 76⟩,
  ⟨933, 132, 6, 8, 76⟩,
  ⟨933, 133, 6, 8, 90⟩,
  ⟨933, 160, 6, 8, 72⟩,
  ⟨933, 161, 6, 8, 86⟩,
  ⟨933, 164, 6, 8, 86⟩,
  ⟨933, 165, 6, 8, 88⟩,
  ⟨933, 256, 8, 8, 48⟩,
  ⟨933, 257, 6, 8, 76⟩,
  ⟨933, 260, 6, 8, 76⟩,
  ⟨933, 261, 6, 8, 90⟩,
  ⟨933, 288, 6, 8, 72⟩,
  ⟨933, 289, 6, 8, 86⟩,
  ⟨933, 292, 6, 8, 86⟩,
  ⟨933, 293, 6, 8, 88⟩,
  ⟨933, 384, 6, 8, 72⟩,
  ⟨933, 385, 6, 8, 86⟩,
  ⟨933, 388, 6, 8, 86⟩,
  ⟨933, 389, 6, 8, 88⟩,
  ⟨933, 416, 4, 8, 82⟩,
  ⟨933, 417, 4, 8, 84⟩,
  ⟨933, 420, 4, 8, 84⟩,
  ⟨933, 512, 8, 8, 48⟩,
  ⟨933, 513, 6, 8, 76⟩,
  ⟨933, 516, 6, 8, 76⟩,
  ⟨933, 517, 6, 8, 90⟩,
  ⟨933, 544, 6, 8, 72⟩,
  ⟨933, 545, 6, 8, 86⟩,
  ⟨933, 548, 6, 8, 86⟩,
  ⟨933, 549, 6, 8, 88⟩,
  ⟨933, 640, 6, 8, 72⟩,
  ⟨933, 641, 6, 8, 86⟩,
  ⟨933, 644, 6, 8, 86⟩,
  ⟨933, 645, 6, 8, 88⟩,
  ⟨933, 672, 4, 8, 82⟩,
  ⟨933, 673, 4, 8, 84⟩,
  ⟨933, 676, 4, 8, 84⟩,
  ⟨933, 768, 6, 8, 72⟩,
  ⟨933, 769, 6, 8, 86⟩,
  ⟨933, 772, 6, 8, 86⟩,
  ⟨933, 773, 6, 8, 88⟩,
  ⟨933, 800, 4, 8, 82⟩,
  ⟨933, 801, 4, 8, 84⟩,
  ⟨933, 804, 4, 8, 84⟩,
  ⟨933, 896, 4, 8, 82⟩,
  ⟨933, 897, 4, 8, 84⟩,
  ⟨933, 900, 4, 8, 84⟩,
  ⟨933, 928, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range933Keys : erdos1011PriceS10A4L5Range933Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range933Domain 933 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range933Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range933Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range933 {R J : Nat}
    (hR : 933 ≤ R ∧ R < 934) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range933Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range933Keys erdos1011PriceS10A4L5Range933Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range933
