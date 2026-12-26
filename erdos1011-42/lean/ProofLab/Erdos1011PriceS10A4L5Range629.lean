import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range629Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range629Table : List Erdos1011PriceWitness := [
  ⟨629, 1, 8, 6, 48⟩,
  ⟨629, 4, 8, 4, 46⟩,
  ⟨629, 5, 8, 6, 80⟩,
  ⟨629, 16, 8, 6, 48⟩,
  ⟨629, 20, 8, 6, 80⟩,
  ⟨629, 32, 8, 8, 48⟩,
  ⟨629, 33, 8, 8, 80⟩,
  ⟨629, 36, 8, 8, 80⟩,
  ⟨629, 37, 6, 8, 96⟩,
  ⟨629, 48, 8, 8, 80⟩,
  ⟨629, 52, 6, 8, 96⟩,
  ⟨629, 64, 8, 8, 48⟩,
  ⟨629, 65, 8, 8, 80⟩,
  ⟨629, 68, 8, 8, 80⟩,
  ⟨629, 69, 6, 8, 96⟩,
  ⟨629, 80, 8, 8, 80⟩,
  ⟨629, 84, 6, 8, 96⟩,
  ⟨629, 96, 6, 8, 76⟩,
  ⟨629, 97, 6, 8, 88⟩,
  ⟨629, 100, 6, 8, 90⟩,
  ⟨629, 101, 6, 8, 90⟩,
  ⟨629, 112, 6, 8, 88⟩,
  ⟨629, 116, 6, 8, 90⟩,
  ⟨629, 512, 8, 8, 48⟩,
  ⟨629, 513, 8, 8, 80⟩,
  ⟨629, 516, 8, 8, 80⟩,
  ⟨629, 517, 6, 8, 96⟩,
  ⟨629, 528, 8, 8, 80⟩,
  ⟨629, 532, 6, 8, 96⟩,
  ⟨629, 544, 6, 8, 76⟩,
  ⟨629, 545, 6, 8, 88⟩,
  ⟨629, 548, 6, 8, 90⟩,
  ⟨629, 549, 6, 8, 90⟩,
  ⟨629, 560, 6, 8, 88⟩,
  ⟨629, 564, 6, 8, 90⟩,
  ⟨629, 576, 6, 8, 76⟩,
  ⟨629, 577, 6, 8, 88⟩,
  ⟨629, 580, 6, 8, 90⟩,
  ⟨629, 581, 6, 8, 90⟩,
  ⟨629, 592, 6, 8, 88⟩,
  ⟨629, 596, 6, 8, 90⟩,
  ⟨629, 608, 4, 8, 82⟩,
  ⟨629, 609, 4, 8, 76⟩,
  ⟨629, 612, 4, 8, 84⟩,
  ⟨629, 624, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L5Range629Keys : erdos1011PriceS10A4L5Range629Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range629Domain 629 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range629Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range629Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range629 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 630) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range629Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range629Keys erdos1011PriceS10A4L5Range629Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range629
