import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range621Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range621Table : List Erdos1011PriceWitness := [
  ⟨621, 1, 8, 4, 46⟩,
  ⟨621, 4, 8, 6, 48⟩,
  ⟨621, 5, 8, 6, 80⟩,
  ⟨621, 8, 8, 6, 48⟩,
  ⟨621, 9, 8, 6, 80⟩,
  ⟨621, 32, 8, 8, 48⟩,
  ⟨621, 33, 8, 8, 80⟩,
  ⟨621, 36, 8, 8, 80⟩,
  ⟨621, 37, 6, 8, 96⟩,
  ⟨621, 40, 8, 8, 80⟩,
  ⟨621, 41, 6, 8, 96⟩,
  ⟨621, 64, 8, 8, 48⟩,
  ⟨621, 65, 8, 8, 80⟩,
  ⟨621, 68, 8, 8, 80⟩,
  ⟨621, 69, 6, 8, 96⟩,
  ⟨621, 72, 8, 8, 80⟩,
  ⟨621, 73, 6, 8, 96⟩,
  ⟨621, 96, 6, 8, 76⟩,
  ⟨621, 97, 6, 8, 90⟩,
  ⟨621, 100, 6, 8, 88⟩,
  ⟨621, 101, 6, 8, 90⟩,
  ⟨621, 104, 6, 8, 88⟩,
  ⟨621, 105, 6, 8, 90⟩,
  ⟨621, 512, 8, 8, 48⟩,
  ⟨621, 513, 8, 8, 80⟩,
  ⟨621, 516, 8, 8, 80⟩,
  ⟨621, 517, 6, 8, 96⟩,
  ⟨621, 520, 8, 8, 80⟩,
  ⟨621, 521, 6, 8, 96⟩,
  ⟨621, 544, 6, 8, 76⟩,
  ⟨621, 545, 6, 8, 90⟩,
  ⟨621, 548, 6, 8, 88⟩,
  ⟨621, 549, 6, 8, 90⟩,
  ⟨621, 552, 6, 8, 88⟩,
  ⟨621, 553, 6, 8, 90⟩,
  ⟨621, 576, 6, 8, 76⟩,
  ⟨621, 577, 6, 8, 90⟩,
  ⟨621, 580, 6, 8, 88⟩,
  ⟨621, 581, 6, 8, 90⟩,
  ⟨621, 584, 6, 8, 88⟩,
  ⟨621, 585, 6, 8, 90⟩,
  ⟨621, 608, 4, 8, 82⟩,
  ⟨621, 609, 4, 8, 84⟩,
  ⟨621, 612, 4, 8, 76⟩,
  ⟨621, 616, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range621Keys : erdos1011PriceS10A4L5Range621Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range621Domain 621 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range621Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range621Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range621 {R J : Nat}
    (hR : 621 ≤ R ∧ R < 622) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range621Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range621Keys erdos1011PriceS10A4L5Range621Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range621
