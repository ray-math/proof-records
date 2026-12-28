import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range459Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range459Table : List Erdos1011PriceWitness := [
  ⟨459, 1, 6, 8, 48⟩,
  ⟨459, 2, 8, 6, 46⟩,
  ⟨459, 8, 8, 4, 46⟩,
  ⟨459, 9, 6, 8, 74⟩,
  ⟨459, 10, 6, 6, 76⟩,
  ⟨459, 64, 8, 6, 48⟩,
  ⟨459, 66, 6, 6, 76⟩,
  ⟨459, 72, 6, 6, 74⟩,
  ⟨459, 74, 6, 8, 90⟩,
  ⟨459, 128, 6, 8, 48⟩,
  ⟨459, 129, 6, 8, 70⟩,
  ⟨459, 130, 6, 8, 74⟩,
  ⟨459, 136, 6, 8, 74⟩,
  ⟨459, 137, 6, 8, 84⟩,
  ⟨459, 138, 6, 8, 88⟩,
  ⟨459, 192, 6, 8, 72⟩,
  ⟨459, 194, 6, 8, 86⟩,
  ⟨459, 200, 6, 8, 86⟩,
  ⟨459, 202, 6, 8, 88⟩,
  ⟨459, 256, 6, 8, 48⟩,
  ⟨459, 257, 6, 8, 70⟩,
  ⟨459, 258, 6, 8, 74⟩,
  ⟨459, 264, 6, 8, 74⟩,
  ⟨459, 265, 6, 8, 84⟩,
  ⟨459, 266, 6, 8, 88⟩,
  ⟨459, 320, 6, 8, 72⟩,
  ⟨459, 322, 6, 8, 86⟩,
  ⟨459, 328, 6, 8, 86⟩,
  ⟨459, 330, 6, 8, 88⟩,
  ⟨459, 384, 6, 8, 70⟩,
  ⟨459, 385, 4, 8, 76⟩,
  ⟨459, 386, 6, 8, 84⟩,
  ⟨459, 392, 6, 8, 84⟩,
  ⟨459, 393, 4, 8, 78⟩,
  ⟨459, 394, 6, 8, 86⟩,
  ⟨459, 448, 6, 8, 82⟩,
  ⟨459, 450, 4, 8, 84⟩,
  ⟨459, 456, 6, 8, 84⟩,
  ⟨460, 4, 8, 8, 40⟩,
  ⟨460, 8, 8, 8, 40⟩,
  ⟨460, 64, 8, 6, 40⟩,
  ⟨460, 68, 8, 8, 64⟩,
  ⟨460, 72, 8, 8, 64⟩,
  ⟨460, 128, 8, 8, 40⟩,
  ⟨460, 132, 8, 8, 64⟩,
  ⟨460, 136, 8, 8, 64⟩,
  ⟨460, 192, 8, 8, 64⟩,
  ⟨460, 196, 6, 8, 72⟩,
  ⟨460, 200, 6, 8, 72⟩,
  ⟨460, 256, 8, 8, 40⟩,
  ⟨460, 260, 8, 8, 64⟩,
  ⟨460, 264, 8, 8, 64⟩,
  ⟨460, 320, 8, 8, 64⟩,
  ⟨460, 324, 6, 8, 72⟩,
  ⟨460, 328, 6, 8, 72⟩,
  ⟨460, 384, 6, 8, 62⟩,
  ⟨460, 388, 6, 8, 66⟩,
  ⟨460, 392, 6, 8, 66⟩,
  ⟨460, 448, 6, 8, 68⟩,
  ⟨460, 452, 6, 8, 60⟩,
  ⟨460, 456, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L7Range459Keys : erdos1011PriceS10A4L7Range459Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range459Domain 459 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range459Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range459Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range459 {R J : Nat}
    (hR : 459 ≤ R ∧ R < 461) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range459Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range459Keys erdos1011PriceS10A4L7Range459Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range459
