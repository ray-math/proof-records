import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range937Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range937Table : List Erdos1011PriceWitness := [
  ⟨937, 1, 8, 4, 46⟩,
  ⟨937, 8, 8, 4, 46⟩,
  ⟨937, 9, 6, 6, 76⟩,
  ⟨937, 32, 8, 8, 48⟩,
  ⟨937, 33, 6, 8, 76⟩,
  ⟨937, 40, 6, 8, 76⟩,
  ⟨937, 41, 6, 8, 90⟩,
  ⟨937, 128, 8, 8, 48⟩,
  ⟨937, 129, 6, 8, 76⟩,
  ⟨937, 136, 6, 8, 76⟩,
  ⟨937, 137, 6, 8, 90⟩,
  ⟨937, 160, 6, 8, 72⟩,
  ⟨937, 161, 6, 8, 86⟩,
  ⟨937, 168, 6, 8, 86⟩,
  ⟨937, 169, 6, 8, 88⟩,
  ⟨937, 256, 8, 8, 48⟩,
  ⟨937, 257, 6, 8, 76⟩,
  ⟨937, 264, 6, 8, 76⟩,
  ⟨937, 265, 6, 8, 90⟩,
  ⟨937, 288, 6, 8, 72⟩,
  ⟨937, 289, 6, 8, 86⟩,
  ⟨937, 296, 6, 8, 86⟩,
  ⟨937, 297, 6, 8, 88⟩,
  ⟨937, 384, 6, 8, 72⟩,
  ⟨937, 385, 6, 8, 86⟩,
  ⟨937, 392, 6, 8, 86⟩,
  ⟨937, 393, 6, 8, 88⟩,
  ⟨937, 416, 4, 8, 82⟩,
  ⟨937, 417, 4, 8, 84⟩,
  ⟨937, 424, 4, 8, 84⟩,
  ⟨937, 512, 8, 8, 48⟩,
  ⟨937, 513, 6, 8, 76⟩,
  ⟨937, 520, 6, 8, 76⟩,
  ⟨937, 521, 6, 8, 90⟩,
  ⟨937, 544, 6, 8, 72⟩,
  ⟨937, 545, 6, 8, 86⟩,
  ⟨937, 552, 6, 8, 86⟩,
  ⟨937, 553, 6, 8, 88⟩,
  ⟨937, 640, 6, 8, 72⟩,
  ⟨937, 641, 6, 8, 86⟩,
  ⟨937, 648, 6, 8, 86⟩,
  ⟨937, 649, 6, 8, 88⟩,
  ⟨937, 672, 4, 8, 82⟩,
  ⟨937, 673, 4, 8, 84⟩,
  ⟨937, 680, 4, 8, 84⟩,
  ⟨937, 768, 6, 8, 72⟩,
  ⟨937, 769, 6, 8, 86⟩,
  ⟨937, 776, 6, 8, 86⟩,
  ⟨937, 777, 6, 8, 88⟩,
  ⟨937, 800, 4, 8, 82⟩,
  ⟨937, 801, 4, 8, 84⟩,
  ⟨937, 808, 4, 8, 84⟩,
  ⟨937, 896, 4, 8, 82⟩,
  ⟨937, 897, 4, 8, 84⟩,
  ⟨937, 904, 4, 8, 84⟩,
  ⟨937, 928, 2, 8, 66⟩]

theorem erdos1011PriceS10A4L5Range937Keys : erdos1011PriceS10A4L5Range937Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range937Domain 937 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range937Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range937Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range937 {R J : Nat}
    (hR : 937 ≤ R ∧ R < 938) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range937Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range937Keys erdos1011PriceS10A4L5Range937Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range937
