import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range427Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range427Table : List Erdos1011PriceWitness := [
  ⟨427, 1, 8, 6, 48⟩,
  ⟨427, 2, 8, 6, 48⟩,
  ⟨427, 8, 8, 4, 46⟩,
  ⟨427, 9, 8, 6, 80⟩,
  ⟨427, 10, 8, 6, 80⟩,
  ⟨427, 32, 8, 8, 48⟩,
  ⟨427, 33, 8, 8, 80⟩,
  ⟨427, 34, 8, 8, 80⟩,
  ⟨427, 40, 8, 8, 80⟩,
  ⟨427, 41, 6, 8, 96⟩,
  ⟨427, 42, 6, 8, 96⟩,
  ⟨427, 128, 8, 8, 48⟩,
  ⟨427, 129, 8, 8, 80⟩,
  ⟨427, 130, 8, 8, 80⟩,
  ⟨427, 136, 8, 8, 80⟩,
  ⟨427, 137, 6, 8, 96⟩,
  ⟨427, 138, 6, 8, 96⟩,
  ⟨427, 160, 6, 8, 76⟩,
  ⟨427, 161, 6, 8, 88⟩,
  ⟨427, 162, 6, 8, 88⟩,
  ⟨427, 168, 6, 8, 90⟩,
  ⟨427, 169, 6, 8, 90⟩,
  ⟨427, 170, 6, 8, 90⟩,
  ⟨427, 256, 8, 8, 48⟩,
  ⟨427, 257, 8, 8, 80⟩,
  ⟨427, 258, 8, 8, 80⟩,
  ⟨427, 264, 8, 8, 80⟩,
  ⟨427, 265, 6, 8, 96⟩,
  ⟨427, 266, 6, 8, 96⟩,
  ⟨427, 288, 6, 8, 76⟩,
  ⟨427, 289, 6, 8, 88⟩,
  ⟨427, 290, 6, 8, 88⟩,
  ⟨427, 296, 6, 8, 90⟩,
  ⟨427, 297, 6, 8, 90⟩,
  ⟨427, 298, 6, 8, 90⟩,
  ⟨427, 384, 6, 8, 76⟩,
  ⟨427, 385, 6, 8, 88⟩,
  ⟨427, 386, 6, 8, 88⟩,
  ⟨427, 392, 6, 8, 90⟩,
  ⟨427, 393, 6, 8, 90⟩,
  ⟨427, 394, 6, 8, 90⟩,
  ⟨427, 416, 4, 8, 82⟩,
  ⟨427, 417, 4, 8, 76⟩,
  ⟨427, 418, 4, 8, 76⟩,
  ⟨427, 424, 4, 8, 84⟩,
  ⟨428, 4, 8, 8, 40⟩,
  ⟨428, 8, 8, 8, 40⟩,
  ⟨428, 32, 8, 8, 40⟩,
  ⟨428, 36, 8, 8, 64⟩,
  ⟨428, 40, 8, 8, 64⟩,
  ⟨428, 128, 8, 8, 40⟩,
  ⟨428, 132, 8, 8, 64⟩,
  ⟨428, 136, 8, 8, 64⟩,
  ⟨428, 160, 8, 8, 64⟩,
  ⟨428, 164, 8, 8, 72⟩,
  ⟨428, 168, 8, 8, 72⟩,
  ⟨428, 256, 8, 8, 40⟩,
  ⟨428, 260, 8, 8, 64⟩,
  ⟨428, 264, 8, 8, 64⟩,
  ⟨428, 288, 8, 8, 64⟩,
  ⟨428, 292, 8, 8, 72⟩,
  ⟨428, 296, 8, 8, 72⟩,
  ⟨428, 384, 8, 8, 64⟩,
  ⟨428, 388, 8, 8, 72⟩,
  ⟨428, 392, 8, 8, 72⟩,
  ⟨428, 416, 6, 8, 68⟩,
  ⟨428, 420, 6, 8, 60⟩,
  ⟨428, 424, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range427Keys : erdos1011PriceS10A4L5Range427Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range427Domain 427 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range427Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range427Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range427 {R J : Nat}
    (hR : 427 ≤ R ∧ R < 429) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range427Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range427Keys erdos1011PriceS10A4L5Range427Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range427
