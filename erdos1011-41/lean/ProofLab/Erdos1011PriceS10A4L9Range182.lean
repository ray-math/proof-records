import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range182Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range182Table : List Erdos1011PriceWitness := [
  ⟨182, 2, 8, 8, 40⟩,
  ⟨182, 4, 8, 8, 40⟩,
  ⟨182, 16, 8, 8, 40⟩,
  ⟨182, 18, 6, 8, 62⟩,
  ⟨182, 20, 8, 8, 64⟩,
  ⟨182, 32, 8, 8, 40⟩,
  ⟨182, 34, 6, 8, 62⟩,
  ⟨182, 36, 8, 8, 64⟩,
  ⟨182, 128, 8, 6, 40⟩,
  ⟨182, 130, 6, 8, 64⟩,
  ⟨182, 132, 8, 8, 64⟩,
  ⟨182, 144, 8, 8, 64⟩,
  ⟨182, 146, 6, 8, 68⟩,
  ⟨182, 148, 6, 8, 72⟩,
  ⟨182, 160, 8, 8, 64⟩,
  ⟨182, 162, 6, 8, 68⟩,
  ⟨182, 164, 6, 8, 72⟩,
  ⟨183, 1, 8, 6, 48⟩,
  ⟨183, 2, 6, 8, 46⟩,
  ⟨183, 4, 8, 6, 48⟩,
  ⟨183, 5, 6, 8, 76⟩,
  ⟨183, 16, 8, 6, 48⟩,
  ⟨183, 17, 6, 8, 76⟩,
  ⟨183, 18, 6, 8, 70⟩,
  ⟨183, 20, 6, 8, 76⟩,
  ⟨183, 21, 6, 8, 88⟩,
  ⟨183, 32, 8, 6, 48⟩,
  ⟨183, 33, 6, 8, 76⟩,
  ⟨183, 34, 6, 8, 70⟩,
  ⟨183, 36, 6, 8, 76⟩,
  ⟨183, 37, 6, 8, 88⟩,
  ⟨183, 128, 8, 4, 46⟩,
  ⟨183, 129, 6, 6, 78⟩,
  ⟨183, 130, 6, 8, 72⟩,
  ⟨183, 132, 6, 6, 76⟩,
  ⟨183, 133, 6, 8, 90⟩,
  ⟨183, 144, 6, 6, 76⟩,
  ⟨183, 145, 6, 8, 90⟩,
  ⟨183, 146, 6, 8, 84⟩,
  ⟨183, 148, 6, 8, 90⟩,
  ⟨183, 149, 6, 8, 90⟩,
  ⟨183, 160, 6, 6, 78⟩,
  ⟨183, 161, 6, 8, 90⟩,
  ⟨183, 162, 6, 8, 84⟩,
  ⟨183, 164, 6, 8, 90⟩,
  ⟨183, 165, 6, 8, 90⟩,
  ⟨184, 8, 8, 8, 32⟩,
  ⟨184, 16, 8, 8, 32⟩,
  ⟨184, 32, 8, 8, 32⟩,
  ⟨184, 40, 8, 8, 48⟩,
  ⟨184, 128, 8, 6, 32⟩,
  ⟨184, 136, 8, 8, 48⟩,
  ⟨184, 144, 8, 8, 48⟩,
  ⟨184, 160, 8, 8, 48⟩,
  ⟨184, 168, 8, 8, 48⟩,
  ⟨185, 1, 8, 6, 40⟩,
  ⟨185, 8, 8, 8, 40⟩,
  ⟨185, 9, 8, 8, 64⟩,
  ⟨185, 16, 8, 8, 40⟩,
  ⟨185, 17, 6, 8, 64⟩,
  ⟨185, 32, 8, 8, 40⟩,
  ⟨185, 33, 8, 8, 64⟩,
  ⟨185, 40, 8, 8, 64⟩,
  ⟨185, 41, 8, 8, 72⟩,
  ⟨185, 128, 8, 6, 38⟩,
  ⟨185, 129, 8, 6, 64⟩,
  ⟨185, 136, 8, 8, 64⟩,
  ⟨185, 137, 8, 8, 72⟩,
  ⟨185, 144, 8, 8, 64⟩,
  ⟨185, 145, 6, 8, 72⟩,
  ⟨185, 160, 8, 8, 64⟩,
  ⟨185, 161, 8, 8, 72⟩,
  ⟨185, 168, 8, 8, 72⟩,
  ⟨185, 169, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L9Range182Keys : erdos1011PriceS10A4L9Range182Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range182Domain 182 4 := by decide +kernel

theorem erdos1011PriceS10A4L9Range182Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range182Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range182 {R J : Nat}
    (hR : 182 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range182Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range182Keys erdos1011PriceS10A4L9Range182Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range182
