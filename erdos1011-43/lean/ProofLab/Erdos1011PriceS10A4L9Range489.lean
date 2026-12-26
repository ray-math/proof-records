import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range489Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range489Table : List Erdos1011PriceWitness := [
  ⟨489, 1, 8, 6, 48⟩,
  ⟨489, 8, 8, 4, 46⟩,
  ⟨489, 9, 6, 6, 74⟩,
  ⟨489, 32, 8, 6, 46⟩,
  ⟨489, 33, 6, 6, 76⟩,
  ⟨489, 40, 6, 6, 76⟩,
  ⟨489, 41, 6, 8, 90⟩,
  ⟨489, 64, 6, 8, 48⟩,
  ⟨489, 65, 6, 8, 72⟩,
  ⟨489, 72, 6, 8, 74⟩,
  ⟨489, 73, 6, 8, 86⟩,
  ⟨489, 128, 6, 8, 48⟩,
  ⟨489, 129, 6, 8, 72⟩,
  ⟨489, 136, 6, 8, 74⟩,
  ⟨489, 137, 6, 8, 86⟩,
  ⟨489, 160, 6, 8, 74⟩,
  ⟨489, 161, 6, 8, 86⟩,
  ⟨489, 168, 6, 8, 88⟩,
  ⟨489, 169, 6, 8, 88⟩,
  ⟨489, 256, 6, 8, 48⟩,
  ⟨489, 264, 6, 8, 74⟩,
  ⟨489, 288, 6, 8, 74⟩,
  ⟨489, 296, 6, 8, 88⟩,
  ⟨489, 320, 6, 8, 70⟩,
  ⟨489, 328, 6, 8, 84⟩,
  ⟨490, 2, 8, 4, 46⟩,
  ⟨490, 8, 8, 4, 46⟩,
  ⟨490, 10, 8, 6, 76⟩,
  ⟨490, 32, 8, 6, 48⟩,
  ⟨490, 34, 8, 6, 78⟩,
  ⟨490, 40, 8, 6, 80⟩,
  ⟨490, 42, 6, 6, 96⟩,
  ⟨490, 64, 8, 8, 48⟩,
  ⟨490, 66, 6, 8, 76⟩,
  ⟨490, 72, 6, 8, 76⟩,
  ⟨490, 74, 6, 8, 90⟩,
  ⟨490, 128, 8, 8, 48⟩,
  ⟨490, 130, 6, 8, 76⟩,
  ⟨490, 136, 6, 8, 76⟩,
  ⟨490, 138, 6, 8, 90⟩,
  ⟨490, 160, 6, 8, 74⟩,
  ⟨490, 162, 6, 8, 88⟩,
  ⟨490, 168, 6, 8, 88⟩,
  ⟨490, 170, 6, 8, 90⟩,
  ⟨490, 256, 8, 6, 48⟩,
  ⟨490, 258, 8, 6, 80⟩,
  ⟨490, 264, 8, 6, 78⟩,
  ⟨490, 266, 6, 6, 96⟩,
  ⟨490, 288, 6, 8, 80⟩,
  ⟨490, 290, 6, 8, 94⟩,
  ⟨490, 296, 6, 8, 94⟩,
  ⟨490, 298, 6, 8, 96⟩,
  ⟨490, 320, 6, 8, 74⟩,
  ⟨490, 322, 6, 8, 88⟩,
  ⟨490, 328, 6, 8, 88⟩,
  ⟨490, 330, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L9Range489Keys : erdos1011PriceS10A4L9Range489Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range489Domain 489 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range489Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range489Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range489 {R J : Nat}
    (hR : 489 ≤ R ∧ R < 491) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range489Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range489Keys erdos1011PriceS10A4L9Range489Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range489
