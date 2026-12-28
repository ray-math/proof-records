import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range430Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range430Table : List Erdos1011PriceWitness := [
  ⟨430, 2, 8, 6, 48⟩,
  ⟨430, 4, 6, 8, 48⟩,
  ⟨430, 8, 8, 6, 46⟩,
  ⟨430, 10, 6, 6, 76⟩,
  ⟨430, 32, 8, 4, 46⟩,
  ⟨430, 34, 6, 6, 74⟩,
  ⟨430, 36, 6, 8, 74⟩,
  ⟨430, 40, 6, 6, 76⟩,
  ⟨430, 42, 6, 8, 90⟩,
  ⟨430, 128, 6, 8, 48⟩,
  ⟨430, 130, 6, 8, 72⟩,
  ⟨430, 132, 6, 8, 70⟩,
  ⟨430, 136, 6, 8, 74⟩,
  ⟨430, 138, 6, 8, 86⟩,
  ⟨430, 160, 6, 8, 74⟩,
  ⟨430, 162, 6, 8, 86⟩,
  ⟨430, 164, 6, 8, 84⟩,
  ⟨430, 168, 6, 8, 88⟩,
  ⟨430, 170, 6, 8, 88⟩,
  ⟨430, 256, 6, 8, 48⟩,
  ⟨430, 258, 6, 8, 72⟩,
  ⟨430, 260, 6, 8, 70⟩,
  ⟨430, 264, 6, 8, 74⟩,
  ⟨430, 266, 6, 8, 86⟩,
  ⟨430, 288, 6, 8, 74⟩,
  ⟨430, 290, 6, 8, 86⟩,
  ⟨430, 292, 6, 8, 84⟩,
  ⟨430, 296, 6, 8, 88⟩,
  ⟨430, 298, 6, 8, 88⟩,
  ⟨430, 384, 6, 8, 70⟩,
  ⟨430, 386, 6, 8, 82⟩,
  ⟨430, 388, 4, 8, 76⟩,
  ⟨430, 392, 6, 8, 84⟩,
  ⟨430, 394, 4, 8, 84⟩,
  ⟨430, 416, 6, 8, 84⟩,
  ⟨430, 418, 6, 8, 84⟩,
  ⟨430, 420, 4, 8, 78⟩,
  ⟨430, 424, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L7Range430Keys : erdos1011PriceS10A4L7Range430Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range430Domain 430 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range430Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range430Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range430 {R J : Nat}
    (hR : 430 ≤ R ∧ R < 431) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range430Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range430Keys erdos1011PriceS10A4L7Range430Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range430
