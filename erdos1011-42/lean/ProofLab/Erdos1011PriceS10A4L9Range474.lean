import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range474Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 8, 4, 46⟩,
  ⟨474, 8, 8, 6, 48⟩,
  ⟨474, 10, 6, 6, 78⟩,
  ⟨474, 16, 8, 6, 48⟩,
  ⟨474, 18, 6, 6, 76⟩,
  ⟨474, 64, 8, 6, 48⟩,
  ⟨474, 66, 6, 6, 76⟩,
  ⟨474, 72, 6, 8, 76⟩,
  ⟨474, 74, 6, 8, 90⟩,
  ⟨474, 80, 6, 8, 76⟩,
  ⟨474, 82, 6, 8, 90⟩,
  ⟨474, 128, 6, 8, 46⟩,
  ⟨474, 130, 6, 8, 72⟩,
  ⟨474, 136, 6, 8, 70⟩,
  ⟨474, 138, 6, 8, 84⟩,
  ⟨474, 144, 6, 8, 70⟩,
  ⟨474, 146, 6, 8, 84⟩,
  ⟨474, 256, 8, 6, 48⟩,
  ⟨474, 258, 6, 6, 78⟩,
  ⟨474, 264, 6, 8, 76⟩,
  ⟨474, 266, 6, 8, 90⟩,
  ⟨474, 272, 6, 8, 76⟩,
  ⟨474, 274, 6, 8, 90⟩,
  ⟨474, 320, 6, 8, 76⟩,
  ⟨474, 322, 6, 8, 90⟩,
  ⟨474, 328, 6, 8, 88⟩,
  ⟨474, 330, 6, 8, 90⟩,
  ⟨474, 336, 6, 8, 88⟩,
  ⟨474, 338, 6, 8, 90⟩,
  ⟨475, 1, 6, 6, 48⟩,
  ⟨475, 2, 6, 4, 48⟩,
  ⟨475, 8, 6, 4, 48⟩,
  ⟨475, 9, 6, 6, 80⟩,
  ⟨475, 10, 6, 6, 80⟩,
  ⟨475, 16, 6, 4, 48⟩,
  ⟨475, 17, 6, 6, 80⟩,
  ⟨475, 18, 6, 6, 78⟩,
  ⟨475, 64, 6, 4, 48⟩,
  ⟨475, 65, 6, 6, 80⟩,
  ⟨475, 66, 6, 6, 78⟩,
  ⟨475, 72, 6, 6, 78⟩,
  ⟨475, 73, 4, 8, 96⟩,
  ⟨475, 74, 6, 6, 100⟩,
  ⟨475, 80, 6, 6, 80⟩,
  ⟨475, 81, 4, 8, 96⟩,
  ⟨475, 82, 6, 6, 100⟩,
  ⟨475, 128, 6, 6, 48⟩,
  ⟨475, 129, 4, 8, 74⟩,
  ⟨475, 130, 6, 6, 80⟩,
  ⟨475, 136, 6, 6, 80⟩,
  ⟨475, 137, 4, 8, 88⟩,
  ⟨475, 138, 4, 8, 96⟩,
  ⟨475, 144, 6, 6, 80⟩,
  ⟨475, 145, 4, 8, 88⟩,
  ⟨475, 146, 4, 8, 96⟩,
  ⟨475, 256, 6, 6, 48⟩,
  ⟨475, 258, 6, 6, 80⟩,
  ⟨475, 264, 6, 6, 80⟩,
  ⟨475, 266, 4, 8, 96⟩,
  ⟨475, 272, 6, 6, 80⟩,
  ⟨475, 274, 4, 8, 96⟩,
  ⟨475, 320, 6, 6, 80⟩,
  ⟨475, 322, 4, 8, 96⟩,
  ⟨475, 328, 4, 8, 96⟩,
  ⟨475, 330, 4, 8, 102⟩,
  ⟨475, 336, 4, 8, 96⟩,
  ⟨475, 338, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L9Range474Keys : erdos1011PriceS10A4L9Range474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range474Domain 474 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range474Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 476) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range474Keys erdos1011PriceS10A4L9Range474Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range474
