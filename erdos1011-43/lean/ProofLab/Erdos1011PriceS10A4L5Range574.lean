import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range574Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range574Table : List Erdos1011PriceWitness := [
  ⟨574, 2, 8, 6, 48⟩,
  ⟨574, 4, 8, 8, 48⟩,
  ⟨574, 8, 8, 8, 48⟩,
  ⟨574, 10, 8, 8, 80⟩,
  ⟨574, 16, 8, 6, 48⟩,
  ⟨574, 18, 8, 8, 80⟩,
  ⟨574, 20, 8, 8, 80⟩,
  ⟨574, 32, 8, 8, 48⟩,
  ⟨574, 34, 8, 8, 80⟩,
  ⟨574, 36, 8, 8, 80⟩,
  ⟨574, 40, 8, 8, 80⟩,
  ⟨574, 42, 6, 8, 96⟩,
  ⟨574, 48, 8, 8, 80⟩,
  ⟨574, 50, 8, 8, 96⟩,
  ⟨574, 52, 6, 8, 96⟩,
  ⟨574, 512, 8, 8, 48⟩,
  ⟨574, 514, 8, 8, 80⟩,
  ⟨574, 516, 8, 8, 80⟩,
  ⟨574, 520, 8, 8, 80⟩,
  ⟨574, 522, 6, 8, 96⟩,
  ⟨574, 528, 8, 8, 80⟩,
  ⟨574, 530, 8, 8, 96⟩,
  ⟨574, 532, 6, 8, 96⟩,
  ⟨574, 544, 8, 8, 80⟩,
  ⟨574, 546, 6, 8, 96⟩,
  ⟨574, 548, 6, 8, 90⟩,
  ⟨574, 552, 6, 8, 90⟩,
  ⟨574, 554, 6, 8, 90⟩,
  ⟨574, 560, 6, 8, 96⟩,
  ⟨574, 562, 6, 8, 96⟩,
  ⟨574, 564, 6, 8, 90⟩,
  ⟨575, 1, 6, 6, 56⟩,
  ⟨575, 2, 6, 6, 56⟩,
  ⟨575, 4, 6, 6, 56⟩,
  ⟨575, 5, 6, 8, 86⟩,
  ⟨575, 8, 6, 6, 56⟩,
  ⟨575, 9, 6, 8, 86⟩,
  ⟨575, 10, 6, 8, 86⟩,
  ⟨575, 16, 6, 6, 56⟩,
  ⟨575, 18, 6, 8, 86⟩,
  ⟨575, 20, 6, 8, 86⟩,
  ⟨575, 32, 6, 6, 56⟩,
  ⟨575, 33, 6, 8, 86⟩,
  ⟨575, 34, 6, 8, 86⟩,
  ⟨575, 36, 6, 8, 86⟩,
  ⟨575, 37, 6, 8, 104⟩,
  ⟨575, 40, 6, 8, 86⟩,
  ⟨575, 41, 6, 8, 104⟩,
  ⟨575, 42, 6, 8, 104⟩,
  ⟨575, 48, 6, 8, 86⟩,
  ⟨575, 50, 6, 8, 104⟩,
  ⟨575, 52, 6, 8, 104⟩,
  ⟨575, 512, 6, 6, 56⟩,
  ⟨575, 513, 6, 8, 86⟩,
  ⟨575, 514, 6, 8, 86⟩,
  ⟨575, 516, 6, 8, 86⟩,
  ⟨575, 517, 6, 8, 104⟩,
  ⟨575, 520, 6, 8, 86⟩,
  ⟨575, 521, 6, 8, 104⟩,
  ⟨575, 522, 6, 8, 104⟩,
  ⟨575, 528, 6, 8, 86⟩,
  ⟨575, 530, 6, 8, 104⟩,
  ⟨575, 532, 6, 8, 104⟩,
  ⟨575, 544, 6, 8, 86⟩,
  ⟨575, 545, 6, 8, 104⟩,
  ⟨575, 546, 6, 8, 104⟩,
  ⟨575, 548, 6, 8, 104⟩,
  ⟨575, 549, 4, 8, 110⟩,
  ⟨575, 552, 6, 8, 104⟩,
  ⟨575, 553, 4, 8, 110⟩,
  ⟨575, 554, 4, 8, 110⟩,
  ⟨575, 560, 6, 8, 104⟩,
  ⟨575, 562, 4, 8, 110⟩,
  ⟨575, 564, 4, 8, 110⟩,
  ⟨576, 64, 8, 8, 16⟩,
  ⟨576, 512, 8, 8, 16⟩,
  ⟨576, 576, 0, 8, 16⟩]

theorem erdos1011PriceS10A4L5Range574Keys : erdos1011PriceS10A4L5Range574Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range574Domain 574 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range574Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range574Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range574 {R J : Nat}
    (hR : 574 ≤ R ∧ R < 577) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range574Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range574Keys erdos1011PriceS10A4L5Range574Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range574
