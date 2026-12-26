import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range215Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 8, 6, 48⟩,
  ⟨215, 2, 6, 8, 46⟩,
  ⟨215, 4, 8, 6, 48⟩,
  ⟨215, 5, 6, 8, 76⟩,
  ⟨215, 16, 8, 4, 46⟩,
  ⟨215, 17, 6, 6, 76⟩,
  ⟨215, 18, 6, 8, 72⟩,
  ⟨215, 20, 6, 6, 78⟩,
  ⟨215, 21, 6, 8, 90⟩,
  ⟨215, 64, 8, 6, 48⟩,
  ⟨215, 65, 6, 8, 76⟩,
  ⟨215, 66, 6, 8, 70⟩,
  ⟨215, 68, 6, 8, 76⟩,
  ⟨215, 69, 6, 8, 88⟩,
  ⟨215, 80, 6, 6, 78⟩,
  ⟨215, 81, 6, 8, 90⟩,
  ⟨215, 82, 6, 8, 84⟩,
  ⟨215, 84, 6, 8, 90⟩,
  ⟨215, 85, 6, 8, 90⟩,
  ⟨215, 128, 8, 6, 48⟩,
  ⟨215, 129, 6, 8, 76⟩,
  ⟨215, 130, 6, 8, 70⟩,
  ⟨215, 132, 6, 8, 76⟩,
  ⟨215, 133, 6, 8, 88⟩,
  ⟨215, 144, 6, 6, 76⟩,
  ⟨215, 145, 6, 8, 90⟩,
  ⟨215, 146, 6, 8, 84⟩,
  ⟨215, 148, 6, 8, 90⟩,
  ⟨215, 149, 6, 8, 90⟩,
  ⟨216, 8, 8, 8, 32⟩,
  ⟨216, 16, 8, 8, 32⟩,
  ⟨216, 64, 8, 8, 32⟩,
  ⟨216, 72, 8, 8, 48⟩,
  ⟨216, 80, 8, 8, 48⟩,
  ⟨216, 128, 8, 8, 32⟩,
  ⟨216, 136, 8, 8, 48⟩,
  ⟨216, 144, 8, 8, 48⟩,
  ⟨217, 1, 8, 6, 40⟩,
  ⟨217, 8, 8, 8, 40⟩,
  ⟨217, 9, 6, 8, 64⟩,
  ⟨217, 16, 8, 8, 40⟩,
  ⟨217, 17, 8, 8, 64⟩,
  ⟨217, 64, 8, 8, 40⟩,
  ⟨217, 65, 8, 8, 64⟩,
  ⟨217, 72, 6, 8, 62⟩,
  ⟨217, 73, 6, 8, 68⟩,
  ⟨217, 80, 8, 8, 64⟩,
  ⟨217, 81, 6, 8, 72⟩,
  ⟨217, 128, 8, 8, 40⟩,
  ⟨217, 129, 8, 8, 64⟩,
  ⟨217, 136, 6, 8, 62⟩,
  ⟨217, 137, 6, 8, 68⟩,
  ⟨217, 144, 8, 8, 64⟩,
  ⟨217, 145, 6, 8, 72⟩,
  ⟨218, 2, 8, 6, 40⟩,
  ⟨218, 8, 8, 8, 40⟩,
  ⟨218, 10, 8, 8, 64⟩,
  ⟨218, 16, 8, 8, 40⟩,
  ⟨218, 18, 8, 8, 64⟩,
  ⟨218, 64, 8, 8, 40⟩,
  ⟨218, 66, 8, 8, 64⟩,
  ⟨218, 72, 8, 8, 64⟩,
  ⟨218, 74, 6, 8, 72⟩,
  ⟨218, 80, 8, 8, 64⟩,
  ⟨218, 82, 6, 8, 72⟩,
  ⟨218, 128, 8, 8, 40⟩,
  ⟨218, 130, 6, 8, 64⟩,
  ⟨218, 136, 6, 8, 62⟩,
  ⟨218, 138, 6, 8, 68⟩,
  ⟨218, 144, 6, 8, 62⟩,
  ⟨218, 146, 6, 8, 68⟩]

theorem erdos1011PriceS10A4L9Range215Keys : erdos1011PriceS10A4L9Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range215Domain 215 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range215Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 219) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range215Keys erdos1011PriceS10A4L9Range215Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range215
