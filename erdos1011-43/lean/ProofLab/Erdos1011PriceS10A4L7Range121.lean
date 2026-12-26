import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range121Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range121Table : List Erdos1011PriceWitness := [
  ⟨121, 1, 8, 8, 40⟩,
  ⟨121, 8, 8, 8, 40⟩,
  ⟨121, 9, 8, 8, 64⟩,
  ⟨121, 16, 8, 8, 40⟩,
  ⟨121, 17, 8, 8, 64⟩,
  ⟨121, 32, 8, 8, 40⟩,
  ⟨121, 33, 8, 8, 64⟩,
  ⟨121, 40, 8, 8, 64⟩,
  ⟨121, 41, 8, 8, 72⟩,
  ⟨121, 64, 8, 8, 40⟩,
  ⟨121, 72, 8, 8, 64⟩,
  ⟨121, 80, 8, 8, 64⟩,
  ⟨122, 2, 8, 6, 40⟩,
  ⟨122, 8, 8, 8, 40⟩,
  ⟨122, 10, 8, 8, 64⟩,
  ⟨122, 16, 8, 8, 40⟩,
  ⟨122, 18, 8, 8, 64⟩,
  ⟨122, 32, 8, 8, 40⟩,
  ⟨122, 34, 8, 8, 64⟩,
  ⟨122, 40, 8, 8, 64⟩,
  ⟨122, 42, 8, 8, 72⟩,
  ⟨122, 64, 8, 8, 40⟩,
  ⟨122, 66, 8, 8, 64⟩,
  ⟨122, 72, 8, 8, 64⟩,
  ⟨122, 74, 8, 8, 72⟩,
  ⟨122, 80, 8, 8, 64⟩,
  ⟨122, 82, 8, 8, 72⟩,
  ⟨123, 1, 8, 8, 48⟩,
  ⟨123, 2, 8, 6, 48⟩,
  ⟨123, 8, 8, 6, 48⟩,
  ⟨123, 9, 8, 8, 80⟩,
  ⟨123, 10, 8, 8, 80⟩,
  ⟨123, 16, 8, 8, 48⟩,
  ⟨123, 17, 8, 8, 80⟩,
  ⟨123, 18, 8, 8, 80⟩,
  ⟨123, 32, 8, 8, 48⟩,
  ⟨123, 33, 8, 8, 80⟩,
  ⟨123, 34, 8, 8, 80⟩,
  ⟨123, 40, 8, 8, 80⟩,
  ⟨123, 41, 6, 8, 96⟩,
  ⟨123, 42, 8, 8, 96⟩,
  ⟨123, 64, 8, 8, 48⟩,
  ⟨123, 66, 8, 8, 80⟩,
  ⟨123, 72, 8, 8, 80⟩,
  ⟨123, 74, 8, 8, 96⟩,
  ⟨123, 80, 8, 8, 80⟩,
  ⟨123, 82, 6, 8, 96⟩,
  ⟨124, 4, 8, 8, 40⟩,
  ⟨124, 8, 8, 8, 40⟩,
  ⟨124, 16, 8, 8, 40⟩,
  ⟨124, 20, 8, 8, 64⟩,
  ⟨124, 32, 8, 8, 40⟩,
  ⟨124, 36, 8, 8, 64⟩,
  ⟨124, 40, 8, 8, 64⟩,
  ⟨124, 64, 8, 8, 40⟩,
  ⟨124, 68, 8, 8, 64⟩,
  ⟨124, 72, 8, 8, 64⟩,
  ⟨124, 80, 8, 8, 64⟩,
  ⟨124, 84, 8, 8, 72⟩,
  ⟨125, 1, 8, 6, 48⟩,
  ⟨125, 4, 8, 6, 48⟩,
  ⟨125, 5, 8, 8, 80⟩,
  ⟨125, 8, 8, 8, 48⟩,
  ⟨125, 9, 8, 8, 80⟩,
  ⟨125, 16, 8, 8, 48⟩,
  ⟨125, 17, 8, 8, 80⟩,
  ⟨125, 20, 8, 8, 80⟩,
  ⟨125, 21, 8, 8, 96⟩,
  ⟨125, 32, 8, 8, 48⟩,
  ⟨125, 33, 8, 8, 80⟩,
  ⟨125, 36, 8, 8, 80⟩,
  ⟨125, 37, 8, 8, 96⟩,
  ⟨125, 40, 8, 8, 80⟩,
  ⟨125, 41, 6, 8, 96⟩,
  ⟨125, 64, 8, 8, 48⟩,
  ⟨125, 68, 8, 8, 80⟩,
  ⟨125, 72, 8, 8, 80⟩,
  ⟨125, 80, 8, 8, 80⟩,
  ⟨125, 84, 6, 8, 96⟩]

theorem erdos1011PriceS10A4L7Range121Keys : erdos1011PriceS10A4L7Range121Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range121Domain 121 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range121Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range121Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range121 {R J : Nat}
    (hR : 121 ≤ R ∧ R < 126) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range121Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range121Keys erdos1011PriceS10A4L7Range121Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range121
