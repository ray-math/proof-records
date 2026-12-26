import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range217Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range217Table : List Erdos1011PriceWitness := [
  ⟨217, 1, 8, 8, 40⟩,
  ⟨217, 8, 8, 8, 40⟩,
  ⟨217, 9, 8, 8, 64⟩,
  ⟨217, 16, 8, 8, 40⟩,
  ⟨217, 64, 8, 8, 40⟩,
  ⟨217, 65, 8, 8, 64⟩,
  ⟨217, 72, 8, 8, 64⟩,
  ⟨217, 73, 8, 8, 72⟩,
  ⟨217, 80, 8, 8, 64⟩,
  ⟨217, 128, 8, 8, 40⟩,
  ⟨217, 129, 8, 8, 64⟩,
  ⟨217, 136, 8, 8, 64⟩,
  ⟨217, 137, 8, 8, 72⟩,
  ⟨217, 144, 8, 8, 64⟩,
  ⟨217, 192, 8, 8, 64⟩,
  ⟨217, 193, 8, 8, 72⟩,
  ⟨217, 200, 8, 8, 72⟩,
  ⟨217, 201, 8, 8, 64⟩,
  ⟨217, 208, 8, 8, 72⟩,
  ⟨218, 2, 8, 6, 40⟩,
  ⟨218, 8, 8, 8, 40⟩,
  ⟨218, 10, 8, 8, 64⟩,
  ⟨218, 16, 8, 8, 40⟩,
  ⟨218, 18, 8, 8, 64⟩,
  ⟨218, 64, 8, 8, 40⟩,
  ⟨218, 66, 8, 8, 64⟩,
  ⟨218, 72, 8, 8, 64⟩,
  ⟨218, 74, 8, 8, 72⟩,
  ⟨218, 80, 8, 8, 64⟩,
  ⟨218, 82, 8, 8, 72⟩,
  ⟨218, 128, 8, 8, 40⟩,
  ⟨218, 130, 8, 8, 64⟩,
  ⟨218, 136, 8, 8, 64⟩,
  ⟨218, 138, 8, 8, 72⟩,
  ⟨218, 144, 8, 8, 64⟩,
  ⟨218, 146, 8, 8, 72⟩,
  ⟨218, 192, 8, 8, 64⟩,
  ⟨218, 194, 8, 8, 72⟩,
  ⟨218, 200, 6, 8, 70⟩,
  ⟨218, 202, 6, 8, 64⟩,
  ⟨218, 208, 6, 8, 70⟩,
  ⟨218, 210, 6, 8, 64⟩,
  ⟨219, 1, 8, 8, 48⟩,
  ⟨219, 2, 8, 6, 48⟩,
  ⟨219, 8, 8, 6, 48⟩,
  ⟨219, 9, 8, 8, 80⟩,
  ⟨219, 10, 8, 8, 80⟩,
  ⟨219, 16, 8, 8, 48⟩,
  ⟨219, 18, 8, 8, 80⟩,
  ⟨219, 64, 8, 8, 48⟩,
  ⟨219, 65, 8, 8, 80⟩,
  ⟨219, 66, 8, 8, 80⟩,
  ⟨219, 72, 8, 8, 80⟩,
  ⟨219, 73, 6, 8, 96⟩,
  ⟨219, 74, 8, 8, 96⟩,
  ⟨219, 80, 8, 8, 80⟩,
  ⟨219, 82, 6, 8, 96⟩,
  ⟨219, 128, 8, 8, 48⟩,
  ⟨219, 129, 8, 8, 80⟩,
  ⟨219, 130, 8, 8, 80⟩,
  ⟨219, 136, 8, 8, 80⟩,
  ⟨219, 137, 6, 8, 96⟩,
  ⟨219, 138, 8, 8, 96⟩,
  ⟨219, 144, 8, 8, 80⟩,
  ⟨219, 146, 6, 8, 96⟩,
  ⟨219, 192, 8, 8, 80⟩,
  ⟨219, 193, 6, 8, 90⟩,
  ⟨219, 194, 6, 8, 96⟩,
  ⟨219, 200, 6, 8, 96⟩,
  ⟨219, 201, 6, 8, 90⟩,
  ⟨219, 202, 6, 8, 96⟩,
  ⟨219, 208, 6, 8, 90⟩,
  ⟨219, 210, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range217Keys : erdos1011PriceS10A4L5Range217Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range217Domain 217 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range217Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range217Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range217 {R J : Nat}
    (hR : 217 ≤ R ∧ R < 220) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range217Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range217Keys erdos1011PriceS10A4L5Range217Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range217
