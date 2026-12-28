import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range566Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range566Table : List Erdos1011PriceWitness := [
  ⟨566, 2, 8, 8, 40⟩,
  ⟨566, 4, 8, 8, 40⟩,
  ⟨566, 16, 8, 6, 40⟩,
  ⟨566, 18, 8, 8, 64⟩,
  ⟨566, 20, 8, 8, 64⟩,
  ⟨566, 32, 8, 8, 40⟩,
  ⟨566, 34, 8, 8, 64⟩,
  ⟨566, 36, 8, 8, 64⟩,
  ⟨566, 48, 8, 8, 64⟩,
  ⟨566, 50, 8, 8, 72⟩,
  ⟨566, 52, 8, 8, 72⟩,
  ⟨566, 512, 8, 8, 40⟩,
  ⟨566, 514, 8, 8, 64⟩,
  ⟨566, 516, 8, 8, 64⟩,
  ⟨566, 528, 8, 8, 64⟩,
  ⟨566, 530, 8, 8, 72⟩,
  ⟨566, 532, 8, 8, 72⟩,
  ⟨566, 544, 8, 8, 64⟩,
  ⟨566, 546, 6, 8, 70⟩,
  ⟨566, 548, 6, 8, 70⟩,
  ⟨566, 560, 8, 8, 72⟩,
  ⟨566, 562, 6, 8, 64⟩,
  ⟨566, 564, 6, 8, 64⟩,
  ⟨567, 1, 8, 8, 48⟩,
  ⟨567, 2, 8, 8, 48⟩,
  ⟨567, 4, 8, 6, 48⟩,
  ⟨567, 5, 8, 8, 80⟩,
  ⟨567, 16, 8, 6, 48⟩,
  ⟨567, 18, 8, 8, 80⟩,
  ⟨567, 20, 8, 8, 80⟩,
  ⟨567, 32, 8, 8, 48⟩,
  ⟨567, 33, 8, 8, 80⟩,
  ⟨567, 34, 8, 8, 80⟩,
  ⟨567, 36, 8, 8, 80⟩,
  ⟨567, 37, 6, 8, 96⟩,
  ⟨567, 48, 8, 8, 80⟩,
  ⟨567, 50, 6, 8, 96⟩,
  ⟨567, 52, 8, 8, 96⟩,
  ⟨567, 512, 8, 8, 48⟩,
  ⟨567, 513, 8, 8, 80⟩,
  ⟨567, 514, 8, 8, 80⟩,
  ⟨567, 516, 8, 8, 80⟩,
  ⟨567, 517, 6, 8, 96⟩,
  ⟨567, 528, 8, 8, 80⟩,
  ⟨567, 530, 6, 8, 96⟩,
  ⟨567, 532, 8, 8, 96⟩,
  ⟨567, 544, 8, 8, 80⟩,
  ⟨567, 545, 6, 8, 90⟩,
  ⟨567, 546, 6, 8, 90⟩,
  ⟨567, 548, 6, 8, 96⟩,
  ⟨567, 549, 6, 8, 90⟩,
  ⟨567, 560, 6, 8, 96⟩,
  ⟨567, 562, 6, 8, 90⟩,
  ⟨567, 564, 6, 8, 96⟩,
  ⟨568, 8, 8, 8, 32⟩,
  ⟨568, 16, 8, 8, 32⟩,
  ⟨568, 32, 8, 8, 32⟩,
  ⟨568, 40, 8, 8, 48⟩,
  ⟨568, 48, 8, 8, 48⟩,
  ⟨568, 512, 8, 8, 32⟩,
  ⟨568, 520, 8, 8, 48⟩,
  ⟨568, 528, 8, 8, 48⟩,
  ⟨568, 544, 8, 8, 48⟩,
  ⟨568, 552, 8, 8, 48⟩,
  ⟨568, 560, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range566Keys : erdos1011PriceS10A4L5Range566Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range566Domain 566 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range566Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range566Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range566 {R J : Nat}
    (hR : 566 ≤ R ∧ R < 569) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range566Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range566Keys erdos1011PriceS10A4L5Range566Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range566
