import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range376Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range376Table : List Erdos1011PriceWitness := [
  ⟨376, 8, 8, 8, 40⟩,
  ⟨376, 16, 8, 8, 40⟩,
  ⟨376, 32, 8, 8, 40⟩,
  ⟨376, 40, 6, 8, 64⟩,
  ⟨376, 64, 8, 6, 40⟩,
  ⟨376, 72, 8, 8, 64⟩,
  ⟨376, 80, 8, 8, 64⟩,
  ⟨376, 256, 8, 6, 38⟩,
  ⟨376, 264, 8, 8, 64⟩,
  ⟨376, 272, 8, 8, 64⟩,
  ⟨376, 288, 8, 8, 64⟩,
  ⟨376, 296, 6, 8, 72⟩,
  ⟨376, 320, 8, 8, 64⟩,
  ⟨376, 328, 8, 8, 72⟩,
  ⟨376, 336, 8, 8, 72⟩,
  ⟨377, 1, 6, 6, 48⟩,
  ⟨377, 8, 6, 6, 48⟩,
  ⟨377, 9, 6, 8, 72⟩,
  ⟨377, 16, 6, 8, 46⟩,
  ⟨377, 17, 6, 8, 70⟩,
  ⟨377, 32, 6, 8, 46⟩,
  ⟨377, 33, 6, 8, 70⟩,
  ⟨377, 40, 6, 8, 70⟩,
  ⟨377, 41, 6, 8, 82⟩,
  ⟨377, 64, 8, 6, 46⟩,
  ⟨377, 65, 6, 6, 74⟩,
  ⟨377, 72, 6, 6, 74⟩,
  ⟨377, 73, 6, 8, 86⟩,
  ⟨377, 80, 6, 8, 72⟩,
  ⟨377, 81, 6, 8, 84⟩,
  ⟨377, 256, 8, 6, 46⟩,
  ⟨377, 264, 6, 6, 74⟩,
  ⟨377, 272, 6, 8, 72⟩,
  ⟨377, 288, 6, 8, 72⟩,
  ⟨377, 296, 6, 8, 84⟩,
  ⟨377, 320, 6, 6, 76⟩,
  ⟨377, 328, 6, 8, 88⟩,
  ⟨377, 336, 6, 8, 86⟩,
  ⟨378, 2, 8, 4, 46⟩,
  ⟨378, 8, 8, 6, 48⟩,
  ⟨378, 10, 8, 6, 80⟩,
  ⟨378, 16, 8, 8, 48⟩,
  ⟨378, 18, 6, 8, 76⟩,
  ⟨378, 32, 8, 8, 48⟩,
  ⟨378, 34, 6, 8, 76⟩,
  ⟨378, 40, 6, 8, 74⟩,
  ⟨378, 42, 6, 8, 88⟩,
  ⟨378, 64, 8, 6, 48⟩,
  ⟨378, 66, 8, 6, 78⟩,
  ⟨378, 72, 6, 8, 80⟩,
  ⟨378, 74, 6, 8, 94⟩,
  ⟨378, 80, 6, 8, 74⟩,
  ⟨378, 82, 6, 8, 88⟩,
  ⟨378, 256, 8, 4, 46⟩,
  ⟨378, 258, 8, 6, 76⟩,
  ⟨378, 264, 8, 6, 78⟩,
  ⟨378, 266, 6, 6, 96⟩,
  ⟨378, 272, 6, 8, 76⟩,
  ⟨378, 274, 6, 8, 90⟩,
  ⟨378, 288, 6, 8, 76⟩,
  ⟨378, 290, 6, 8, 90⟩,
  ⟨378, 296, 6, 8, 88⟩,
  ⟨378, 298, 6, 8, 90⟩,
  ⟨378, 320, 8, 6, 80⟩,
  ⟨378, 322, 6, 6, 96⟩,
  ⟨378, 328, 6, 8, 94⟩,
  ⟨378, 330, 6, 8, 96⟩,
  ⟨378, 336, 6, 8, 88⟩,
  ⟨378, 338, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L9Range376Keys : erdos1011PriceS10A4L9Range376Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range376Domain 376 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range376Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range376Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range376 {R J : Nat}
    (hR : 376 ≤ R ∧ R < 379) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range376Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range376Keys erdos1011PriceS10A4L9Range376Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range376
