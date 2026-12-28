import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range442Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range442Table : List Erdos1011PriceWitness := [
  ⟨442, 2, 8, 4, 46⟩,
  ⟨442, 8, 8, 6, 48⟩,
  ⟨442, 10, 6, 6, 78⟩,
  ⟨442, 16, 6, 8, 46⟩,
  ⟨442, 18, 6, 8, 72⟩,
  ⟨442, 32, 8, 6, 48⟩,
  ⟨442, 34, 6, 6, 76⟩,
  ⟨442, 40, 6, 8, 76⟩,
  ⟨442, 42, 6, 8, 90⟩,
  ⟨442, 128, 8, 6, 48⟩,
  ⟨442, 130, 6, 6, 76⟩,
  ⟨442, 136, 6, 8, 76⟩,
  ⟨442, 138, 6, 8, 90⟩,
  ⟨442, 144, 6, 8, 70⟩,
  ⟨442, 146, 6, 8, 84⟩,
  ⟨442, 160, 6, 8, 76⟩,
  ⟨442, 162, 6, 8, 90⟩,
  ⟨442, 168, 6, 8, 88⟩,
  ⟨442, 170, 6, 8, 90⟩,
  ⟨442, 256, 8, 6, 48⟩,
  ⟨442, 258, 6, 6, 78⟩,
  ⟨442, 264, 6, 8, 76⟩,
  ⟨442, 266, 6, 8, 90⟩,
  ⟨442, 272, 6, 8, 70⟩,
  ⟨442, 274, 6, 8, 84⟩,
  ⟨442, 288, 6, 8, 76⟩,
  ⟨442, 290, 6, 8, 90⟩,
  ⟨442, 296, 6, 8, 88⟩,
  ⟨442, 298, 6, 8, 90⟩,
  ⟨443, 1, 6, 6, 48⟩,
  ⟨443, 2, 6, 4, 48⟩,
  ⟨443, 8, 6, 4, 48⟩,
  ⟨443, 9, 6, 6, 80⟩,
  ⟨443, 10, 6, 6, 80⟩,
  ⟨443, 16, 6, 6, 48⟩,
  ⟨443, 17, 4, 8, 74⟩,
  ⟨443, 18, 6, 6, 80⟩,
  ⟨443, 32, 6, 4, 48⟩,
  ⟨443, 33, 6, 6, 80⟩,
  ⟨443, 34, 6, 6, 78⟩,
  ⟨443, 40, 6, 6, 78⟩,
  ⟨443, 41, 4, 8, 96⟩,
  ⟨443, 42, 6, 6, 100⟩,
  ⟨443, 128, 6, 4, 48⟩,
  ⟨443, 129, 6, 6, 80⟩,
  ⟨443, 130, 6, 6, 78⟩,
  ⟨443, 136, 6, 6, 78⟩,
  ⟨443, 137, 4, 8, 96⟩,
  ⟨443, 138, 6, 6, 100⟩,
  ⟨443, 144, 6, 6, 80⟩,
  ⟨443, 145, 4, 8, 88⟩,
  ⟨443, 146, 4, 8, 96⟩,
  ⟨443, 160, 6, 6, 80⟩,
  ⟨443, 161, 4, 8, 96⟩,
  ⟨443, 162, 6, 6, 100⟩,
  ⟨443, 168, 6, 6, 100⟩,
  ⟨443, 169, 4, 8, 102⟩,
  ⟨443, 170, 4, 8, 110⟩,
  ⟨443, 256, 6, 6, 48⟩,
  ⟨443, 258, 6, 6, 80⟩,
  ⟨443, 264, 6, 6, 80⟩,
  ⟨443, 266, 4, 8, 96⟩,
  ⟨443, 272, 4, 8, 74⟩,
  ⟨443, 274, 4, 8, 88⟩,
  ⟨443, 288, 6, 6, 80⟩,
  ⟨443, 290, 4, 8, 96⟩,
  ⟨443, 296, 4, 8, 96⟩,
  ⟨443, 298, 4, 8, 102⟩]

theorem erdos1011PriceS10A4L9Range442Keys : erdos1011PriceS10A4L9Range442Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range442Domain 442 2 := by decide +kernel

theorem erdos1011PriceS10A4L9Range442Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range442Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range442 {R J : Nat}
    (hR : 442 ≤ R ∧ R < 444) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range442Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range442Keys erdos1011PriceS10A4L9Range442Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range442
