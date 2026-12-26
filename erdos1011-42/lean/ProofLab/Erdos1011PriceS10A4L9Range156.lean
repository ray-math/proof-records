import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range156Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range156Table : List Erdos1011PriceWitness := [
  ⟨156, 4, 8, 8, 32⟩,
  ⟨156, 8, 8, 8, 32⟩,
  ⟨156, 16, 8, 8, 32⟩,
  ⟨156, 20, 8, 8, 48⟩,
  ⟨156, 128, 8, 8, 32⟩,
  ⟨156, 132, 8, 8, 48⟩,
  ⟨156, 136, 8, 8, 48⟩,
  ⟨156, 144, 8, 8, 48⟩,
  ⟨156, 148, 8, 8, 48⟩,
  ⟨157, 1, 8, 6, 38⟩,
  ⟨157, 4, 8, 8, 40⟩,
  ⟨157, 5, 8, 8, 64⟩,
  ⟨157, 8, 8, 8, 40⟩,
  ⟨157, 9, 8, 8, 64⟩,
  ⟨157, 16, 8, 8, 40⟩,
  ⟨157, 17, 8, 8, 64⟩,
  ⟨157, 20, 8, 8, 64⟩,
  ⟨157, 21, 8, 8, 72⟩,
  ⟨157, 128, 8, 6, 40⟩,
  ⟨157, 129, 8, 6, 64⟩,
  ⟨157, 132, 8, 8, 64⟩,
  ⟨157, 133, 8, 8, 72⟩,
  ⟨157, 136, 6, 8, 64⟩,
  ⟨157, 137, 6, 8, 72⟩,
  ⟨157, 144, 8, 8, 64⟩,
  ⟨157, 145, 8, 8, 72⟩,
  ⟨157, 148, 8, 8, 72⟩,
  ⟨157, 149, 8, 8, 64⟩,
  ⟨158, 2, 8, 8, 40⟩,
  ⟨158, 4, 8, 8, 40⟩,
  ⟨158, 8, 8, 8, 40⟩,
  ⟨158, 10, 8, 8, 64⟩,
  ⟨158, 16, 8, 8, 40⟩,
  ⟨158, 18, 8, 8, 64⟩,
  ⟨158, 20, 8, 8, 64⟩,
  ⟨158, 128, 8, 6, 40⟩,
  ⟨158, 130, 8, 8, 64⟩,
  ⟨158, 132, 8, 8, 64⟩,
  ⟨158, 136, 8, 8, 64⟩,
  ⟨158, 138, 6, 8, 72⟩,
  ⟨158, 144, 8, 8, 64⟩,
  ⟨158, 146, 8, 8, 72⟩,
  ⟨158, 148, 6, 8, 72⟩,
  ⟨159, 1, 8, 6, 46⟩,
  ⟨159, 2, 6, 8, 48⟩,
  ⟨159, 4, 6, 8, 48⟩,
  ⟨159, 5, 6, 8, 74⟩,
  ⟨159, 8, 6, 8, 48⟩,
  ⟨159, 9, 6, 8, 74⟩,
  ⟨159, 10, 6, 8, 70⟩,
  ⟨159, 16, 8, 6, 48⟩,
  ⟨159, 17, 6, 6, 76⟩,
  ⟨159, 18, 6, 8, 72⟩,
  ⟨159, 20, 6, 8, 72⟩,
  ⟨159, 21, 6, 8, 86⟩,
  ⟨159, 128, 8, 4, 46⟩,
  ⟨159, 129, 6, 6, 76⟩,
  ⟨159, 130, 6, 8, 74⟩,
  ⟨159, 132, 6, 8, 74⟩,
  ⟨159, 133, 6, 8, 88⟩,
  ⟨159, 136, 6, 8, 74⟩,
  ⟨159, 137, 6, 8, 88⟩,
  ⟨159, 138, 6, 8, 84⟩,
  ⟨159, 144, 6, 6, 74⟩,
  ⟨159, 145, 6, 8, 90⟩,
  ⟨159, 146, 6, 8, 86⟩,
  ⟨159, 148, 6, 8, 86⟩,
  ⟨159, 149, 6, 8, 88⟩,
  ⟨160, 32, 8, 8, 16⟩,
  ⟨160, 128, 8, 8, 16⟩,
  ⟨160, 160, 0, 8, 16⟩,
  ⟨161, 1, 8, 8, 24⟩,
  ⟨161, 32, 8, 8, 24⟩,
  ⟨161, 33, 8, 8, 32⟩,
  ⟨161, 128, 8, 8, 24⟩,
  ⟨161, 129, 8, 8, 32⟩,
  ⟨161, 160, 8, 8, 32⟩,
  ⟨161, 161, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L9Range156Keys : erdos1011PriceS10A4L9Range156Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range156Domain 156 6 := by decide +kernel

theorem erdos1011PriceS10A4L9Range156Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range156Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range156 {R J : Nat}
    (hR : 156 ≤ R ∧ R < 162) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range156Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range156Keys erdos1011PriceS10A4L9Range156Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range156
