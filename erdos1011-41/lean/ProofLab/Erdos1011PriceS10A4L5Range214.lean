import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range214Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range214Table : List Erdos1011PriceWitness := [
  ⟨214, 2, 8, 8, 40⟩,
  ⟨214, 4, 8, 8, 40⟩,
  ⟨214, 16, 8, 6, 40⟩,
  ⟨214, 18, 8, 8, 64⟩,
  ⟨214, 20, 8, 8, 64⟩,
  ⟨214, 64, 8, 8, 40⟩,
  ⟨214, 66, 8, 8, 64⟩,
  ⟨214, 68, 8, 8, 64⟩,
  ⟨214, 80, 8, 8, 64⟩,
  ⟨214, 82, 8, 8, 72⟩,
  ⟨214, 84, 8, 8, 72⟩,
  ⟨214, 128, 8, 8, 40⟩,
  ⟨214, 130, 8, 8, 64⟩,
  ⟨214, 132, 8, 8, 64⟩,
  ⟨214, 144, 8, 8, 64⟩,
  ⟨214, 146, 8, 8, 72⟩,
  ⟨214, 148, 8, 8, 72⟩,
  ⟨214, 192, 8, 8, 64⟩,
  ⟨214, 194, 6, 8, 70⟩,
  ⟨214, 196, 6, 8, 70⟩,
  ⟨214, 208, 8, 8, 72⟩,
  ⟨214, 210, 6, 8, 64⟩,
  ⟨214, 212, 6, 8, 64⟩,
  ⟨215, 1, 8, 8, 48⟩,
  ⟨215, 2, 8, 8, 48⟩,
  ⟨215, 4, 8, 6, 48⟩,
  ⟨215, 5, 8, 8, 80⟩,
  ⟨215, 16, 8, 6, 48⟩,
  ⟨215, 18, 8, 8, 80⟩,
  ⟨215, 20, 8, 8, 80⟩,
  ⟨215, 64, 8, 8, 48⟩,
  ⟨215, 65, 8, 8, 80⟩,
  ⟨215, 66, 8, 8, 80⟩,
  ⟨215, 68, 8, 8, 80⟩,
  ⟨215, 69, 6, 8, 96⟩,
  ⟨215, 80, 8, 8, 80⟩,
  ⟨215, 82, 6, 8, 96⟩,
  ⟨215, 84, 8, 8, 96⟩,
  ⟨215, 128, 8, 8, 48⟩,
  ⟨215, 129, 8, 8, 80⟩,
  ⟨215, 130, 8, 8, 80⟩,
  ⟨215, 132, 8, 8, 80⟩,
  ⟨215, 133, 6, 8, 96⟩,
  ⟨215, 144, 8, 8, 80⟩,
  ⟨215, 146, 6, 8, 96⟩,
  ⟨215, 148, 8, 8, 96⟩,
  ⟨215, 192, 8, 8, 80⟩,
  ⟨215, 193, 6, 8, 90⟩,
  ⟨215, 194, 6, 8, 90⟩,
  ⟨215, 196, 6, 8, 96⟩,
  ⟨215, 197, 6, 8, 90⟩,
  ⟨215, 208, 6, 8, 96⟩,
  ⟨215, 210, 6, 8, 90⟩,
  ⟨215, 212, 6, 8, 96⟩,
  ⟨216, 8, 8, 8, 32⟩,
  ⟨216, 16, 8, 8, 32⟩,
  ⟨216, 64, 8, 8, 32⟩,
  ⟨216, 72, 8, 8, 48⟩,
  ⟨216, 80, 8, 8, 48⟩,
  ⟨216, 128, 8, 8, 32⟩,
  ⟨216, 136, 8, 8, 48⟩,
  ⟨216, 144, 8, 8, 48⟩,
  ⟨216, 192, 8, 8, 48⟩,
  ⟨216, 200, 8, 8, 48⟩,
  ⟨216, 208, 8, 8, 48⟩]

theorem erdos1011PriceS10A4L5Range214Keys : erdos1011PriceS10A4L5Range214Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range214Domain 214 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range214Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range214Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range214 {R J : Nat}
    (hR : 214 ≤ R ∧ R < 217) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range214Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range214Keys erdos1011PriceS10A4L5Range214Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range214
