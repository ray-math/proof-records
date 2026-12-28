import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range459Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 8, 6, 48⟩,
  ⟨459, 2, 8, 6, 48⟩,
  ⟨459, 8, 8, 4, 46⟩,
  ⟨459, 9, 8, 6, 80⟩,
  ⟨459, 10, 8, 6, 80⟩,
  ⟨459, 64, 8, 8, 48⟩,
  ⟨459, 65, 8, 8, 80⟩,
  ⟨459, 66, 8, 8, 80⟩,
  ⟨459, 72, 8, 8, 80⟩,
  ⟨459, 73, 6, 8, 96⟩,
  ⟨459, 74, 6, 8, 96⟩,
  ⟨459, 128, 8, 8, 48⟩,
  ⟨459, 129, 8, 8, 80⟩,
  ⟨459, 130, 8, 8, 80⟩,
  ⟨459, 136, 8, 8, 80⟩,
  ⟨459, 137, 6, 8, 96⟩,
  ⟨459, 138, 6, 8, 96⟩,
  ⟨459, 192, 6, 8, 76⟩,
  ⟨459, 193, 6, 8, 88⟩,
  ⟨459, 194, 6, 8, 88⟩,
  ⟨459, 200, 6, 8, 90⟩,
  ⟨459, 201, 6, 8, 90⟩,
  ⟨459, 202, 6, 8, 90⟩,
  ⟨459, 256, 8, 8, 48⟩,
  ⟨459, 257, 8, 8, 80⟩,
  ⟨459, 258, 8, 8, 80⟩,
  ⟨459, 264, 8, 8, 80⟩,
  ⟨459, 265, 6, 8, 96⟩,
  ⟨459, 266, 6, 8, 96⟩,
  ⟨459, 320, 6, 8, 76⟩,
  ⟨459, 321, 6, 8, 88⟩,
  ⟨459, 322, 6, 8, 88⟩,
  ⟨459, 328, 6, 8, 90⟩,
  ⟨459, 329, 6, 8, 90⟩,
  ⟨459, 330, 6, 8, 90⟩,
  ⟨459, 384, 6, 8, 76⟩,
  ⟨459, 385, 6, 8, 88⟩,
  ⟨459, 386, 6, 8, 88⟩,
  ⟨459, 392, 6, 8, 90⟩,
  ⟨459, 393, 6, 8, 90⟩,
  ⟨459, 394, 6, 8, 90⟩,
  ⟨459, 448, 4, 8, 82⟩,
  ⟨459, 449, 4, 8, 76⟩,
  ⟨459, 450, 4, 8, 76⟩,
  ⟨459, 456, 4, 8, 84⟩,
  ⟨460, 4, 8, 8, 40⟩,
  ⟨460, 8, 8, 8, 40⟩,
  ⟨460, 64, 8, 8, 40⟩,
  ⟨460, 68, 8, 8, 64⟩,
  ⟨460, 72, 8, 8, 64⟩,
  ⟨460, 128, 8, 8, 40⟩,
  ⟨460, 132, 8, 8, 64⟩,
  ⟨460, 136, 8, 8, 64⟩,
  ⟨460, 192, 8, 8, 64⟩,
  ⟨460, 196, 8, 8, 72⟩,
  ⟨460, 200, 8, 8, 72⟩,
  ⟨460, 256, 8, 8, 40⟩,
  ⟨460, 260, 8, 8, 64⟩,
  ⟨460, 264, 8, 8, 64⟩,
  ⟨460, 320, 8, 8, 64⟩,
  ⟨460, 324, 8, 8, 72⟩,
  ⟨460, 328, 8, 8, 72⟩,
  ⟨460, 384, 8, 8, 64⟩,
  ⟨460, 388, 8, 8, 72⟩,
  ⟨460, 392, 8, 8, 72⟩,
  ⟨460, 448, 6, 8, 68⟩,
  ⟨460, 452, 6, 8, 60⟩,
  ⟨460, 456, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range459Keys : erdos1011PriceS10A4L5Range459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range459Domain 459 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range459Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range459Keys erdos1011PriceS10A4L5Range459Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range459
