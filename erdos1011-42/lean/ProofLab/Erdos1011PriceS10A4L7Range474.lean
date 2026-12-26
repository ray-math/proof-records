import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range474Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range474Table : List Erdos1011PriceWitness := [
  ⟨474, 2, 8, 4, 46⟩,
  ⟨474, 8, 8, 6, 48⟩,
  ⟨474, 10, 8, 6, 80⟩,
  ⟨474, 16, 8, 6, 48⟩,
  ⟨474, 18, 8, 6, 78⟩,
  ⟨474, 64, 8, 4, 46⟩,
  ⟨474, 66, 8, 6, 76⟩,
  ⟨474, 72, 8, 6, 78⟩,
  ⟨474, 74, 6, 6, 96⟩,
  ⟨474, 80, 8, 6, 80⟩,
  ⟨474, 82, 6, 6, 96⟩,
  ⟨474, 128, 8, 8, 48⟩,
  ⟨474, 130, 6, 8, 76⟩,
  ⟨474, 136, 6, 8, 74⟩,
  ⟨474, 138, 6, 8, 88⟩,
  ⟨474, 144, 6, 8, 74⟩,
  ⟨474, 146, 6, 8, 88⟩,
  ⟨474, 192, 6, 8, 76⟩,
  ⟨474, 194, 6, 8, 90⟩,
  ⟨474, 200, 6, 8, 88⟩,
  ⟨474, 202, 6, 8, 90⟩,
  ⟨474, 208, 6, 8, 88⟩,
  ⟨474, 210, 6, 8, 90⟩,
  ⟨474, 256, 8, 8, 48⟩,
  ⟨474, 258, 6, 8, 76⟩,
  ⟨474, 264, 6, 8, 74⟩,
  ⟨474, 266, 6, 8, 88⟩,
  ⟨474, 272, 6, 8, 74⟩,
  ⟨474, 274, 6, 8, 88⟩,
  ⟨474, 320, 6, 8, 76⟩,
  ⟨474, 322, 6, 8, 90⟩,
  ⟨474, 328, 6, 8, 88⟩,
  ⟨474, 330, 6, 8, 90⟩,
  ⟨474, 336, 6, 8, 88⟩,
  ⟨474, 338, 6, 8, 90⟩,
  ⟨474, 384, 6, 8, 68⟩,
  ⟨474, 386, 4, 8, 82⟩,
  ⟨474, 392, 4, 8, 74⟩,
  ⟨474, 394, 4, 8, 76⟩,
  ⟨474, 400, 4, 8, 74⟩,
  ⟨474, 402, 4, 8, 76⟩,
  ⟨474, 448, 4, 8, 82⟩,
  ⟨474, 450, 4, 8, 84⟩,
  ⟨474, 456, 4, 8, 76⟩,
  ⟨474, 464, 4, 8, 76⟩]

theorem erdos1011PriceS10A4L7Range474Keys : erdos1011PriceS10A4L7Range474Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range474Domain 474 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range474Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range474Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range474 {R J : Nat}
    (hR : 474 ≤ R ∧ R < 475) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range474Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range474Keys erdos1011PriceS10A4L7Range474Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range474
