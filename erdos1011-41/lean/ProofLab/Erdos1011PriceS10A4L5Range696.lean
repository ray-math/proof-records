import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range696Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range696Table : List Erdos1011PriceWitness := [
  ⟨696, 8, 8, 8, 40⟩,
  ⟨696, 16, 8, 8, 40⟩,
  ⟨696, 32, 8, 8, 40⟩,
  ⟨696, 40, 8, 8, 64⟩,
  ⟨696, 48, 8, 8, 64⟩,
  ⟨696, 128, 8, 8, 40⟩,
  ⟨696, 136, 8, 8, 64⟩,
  ⟨696, 144, 8, 8, 64⟩,
  ⟨696, 160, 8, 8, 64⟩,
  ⟨696, 168, 8, 8, 72⟩,
  ⟨696, 176, 8, 8, 72⟩,
  ⟨696, 512, 8, 8, 40⟩,
  ⟨696, 520, 8, 8, 64⟩,
  ⟨696, 528, 8, 8, 64⟩,
  ⟨696, 544, 8, 8, 64⟩,
  ⟨696, 552, 8, 8, 72⟩,
  ⟨696, 560, 8, 8, 72⟩,
  ⟨696, 640, 8, 8, 64⟩,
  ⟨696, 648, 8, 8, 72⟩,
  ⟨696, 656, 8, 8, 72⟩,
  ⟨696, 672, 6, 8, 68⟩,
  ⟨696, 680, 6, 8, 60⟩,
  ⟨696, 688, 6, 8, 60⟩,
  ⟨697, 1, 8, 6, 48⟩,
  ⟨697, 8, 8, 6, 48⟩,
  ⟨697, 9, 6, 8, 80⟩,
  ⟨697, 16, 8, 8, 48⟩,
  ⟨697, 32, 8, 8, 48⟩,
  ⟨697, 33, 6, 8, 78⟩,
  ⟨697, 40, 6, 8, 78⟩,
  ⟨697, 41, 6, 8, 90⟩,
  ⟨697, 48, 6, 8, 76⟩,
  ⟨697, 128, 8, 8, 48⟩,
  ⟨697, 129, 6, 8, 78⟩,
  ⟨697, 136, 6, 8, 78⟩,
  ⟨697, 137, 6, 8, 90⟩,
  ⟨697, 144, 6, 8, 76⟩,
  ⟨697, 160, 6, 8, 76⟩,
  ⟨697, 161, 6, 8, 88⟩,
  ⟨697, 168, 6, 8, 88⟩,
  ⟨697, 169, 6, 8, 88⟩,
  ⟨697, 176, 6, 8, 86⟩,
  ⟨697, 512, 8, 8, 48⟩,
  ⟨697, 513, 6, 8, 78⟩,
  ⟨697, 520, 6, 8, 78⟩,
  ⟨697, 521, 6, 8, 90⟩,
  ⟨697, 528, 6, 8, 76⟩,
  ⟨697, 544, 6, 8, 76⟩,
  ⟨697, 545, 6, 8, 88⟩,
  ⟨697, 552, 6, 8, 88⟩,
  ⟨697, 553, 6, 8, 88⟩,
  ⟨697, 560, 6, 8, 86⟩,
  ⟨697, 640, 6, 8, 76⟩,
  ⟨697, 641, 6, 8, 88⟩,
  ⟨697, 648, 6, 8, 88⟩,
  ⟨697, 649, 6, 8, 88⟩,
  ⟨697, 656, 6, 8, 86⟩,
  ⟨697, 672, 6, 8, 86⟩,
  ⟨697, 673, 6, 8, 86⟩,
  ⟨697, 680, 6, 8, 86⟩,
  ⟨697, 688, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L5Range696Keys : erdos1011PriceS10A4L5Range696Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range696Domain 696 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range696Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range696Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range696 {R J : Nat}
    (hR : 696 ≤ R ∧ R < 698) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range696Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range696Keys erdos1011PriceS10A4L5Range696Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range696
