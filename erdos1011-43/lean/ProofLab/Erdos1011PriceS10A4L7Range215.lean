import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range215Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 8, 8, 48⟩,
  ⟨215, 2, 8, 8, 48⟩,
  ⟨215, 4, 8, 6, 48⟩,
  ⟨215, 5, 8, 8, 80⟩,
  ⟨215, 16, 8, 4, 46⟩,
  ⟨215, 17, 8, 8, 80⟩,
  ⟨215, 18, 8, 8, 80⟩,
  ⟨215, 20, 8, 6, 80⟩,
  ⟨215, 21, 6, 8, 96⟩,
  ⟨215, 64, 8, 6, 48⟩,
  ⟨215, 66, 8, 8, 80⟩,
  ⟨215, 68, 8, 8, 80⟩,
  ⟨215, 80, 8, 6, 80⟩,
  ⟨215, 82, 6, 8, 96⟩,
  ⟨215, 84, 8, 8, 96⟩,
  ⟨215, 128, 8, 8, 48⟩,
  ⟨215, 129, 6, 8, 76⟩,
  ⟨215, 130, 6, 8, 76⟩,
  ⟨215, 132, 8, 8, 80⟩,
  ⟨215, 133, 6, 8, 88⟩,
  ⟨215, 144, 8, 8, 80⟩,
  ⟨215, 145, 6, 8, 90⟩,
  ⟨215, 146, 6, 8, 90⟩,
  ⟨215, 148, 6, 8, 96⟩,
  ⟨215, 149, 6, 8, 90⟩,
  ⟨215, 192, 8, 8, 80⟩,
  ⟨215, 194, 6, 8, 88⟩,
  ⟨215, 196, 6, 8, 94⟩,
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
  ⟨216, 208, 8, 8, 48⟩,
  ⟨217, 1, 8, 8, 40⟩,
  ⟨217, 8, 8, 8, 40⟩,
  ⟨217, 9, 8, 8, 64⟩,
  ⟨217, 16, 8, 8, 40⟩,
  ⟨217, 17, 8, 8, 64⟩,
  ⟨217, 64, 8, 8, 40⟩,
  ⟨217, 72, 8, 8, 64⟩,
  ⟨217, 80, 8, 8, 64⟩,
  ⟨217, 128, 8, 8, 40⟩,
  ⟨217, 129, 8, 8, 64⟩,
  ⟨217, 136, 8, 8, 64⟩,
  ⟨217, 137, 6, 8, 68⟩,
  ⟨217, 144, 8, 8, 64⟩,
  ⟨217, 145, 6, 8, 72⟩,
  ⟨217, 192, 8, 8, 64⟩,
  ⟨217, 200, 6, 8, 72⟩,
  ⟨217, 208, 8, 8, 72⟩]

theorem erdos1011PriceS10A4L7Range215Keys : erdos1011PriceS10A4L7Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range215Domain 215 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range215Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range215Keys erdos1011PriceS10A4L7Range215Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range215
