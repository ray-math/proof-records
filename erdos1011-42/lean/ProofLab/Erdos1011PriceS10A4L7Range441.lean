import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range441Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range441Table : List Erdos1011PriceWitness := [
  ⟨441, 1, 8, 4, 46⟩,
  ⟨441, 8, 8, 6, 48⟩,
  ⟨441, 9, 6, 6, 74⟩,
  ⟨441, 16, 6, 8, 48⟩,
  ⟨441, 17, 6, 8, 74⟩,
  ⟨441, 32, 8, 6, 46⟩,
  ⟨441, 33, 6, 6, 76⟩,
  ⟨441, 40, 6, 6, 76⟩,
  ⟨441, 41, 6, 8, 90⟩,
  ⟨441, 128, 6, 8, 48⟩,
  ⟨441, 129, 6, 8, 74⟩,
  ⟨441, 136, 6, 8, 72⟩,
  ⟨441, 137, 6, 8, 86⟩,
  ⟨441, 144, 6, 8, 70⟩,
  ⟨441, 145, 6, 8, 84⟩,
  ⟨441, 160, 6, 8, 74⟩,
  ⟨441, 161, 6, 8, 88⟩,
  ⟨441, 168, 6, 8, 86⟩,
  ⟨441, 169, 6, 8, 88⟩,
  ⟨441, 256, 6, 8, 48⟩,
  ⟨441, 257, 6, 8, 74⟩,
  ⟨441, 264, 6, 8, 72⟩,
  ⟨441, 265, 6, 8, 86⟩,
  ⟨441, 272, 6, 8, 70⟩,
  ⟨441, 273, 6, 8, 84⟩,
  ⟨441, 288, 6, 8, 74⟩,
  ⟨441, 289, 6, 8, 88⟩,
  ⟨441, 296, 6, 8, 86⟩,
  ⟨441, 297, 6, 8, 88⟩,
  ⟨441, 384, 6, 8, 70⟩,
  ⟨441, 385, 6, 8, 84⟩,
  ⟨441, 392, 6, 8, 82⟩,
  ⟨441, 393, 6, 8, 84⟩,
  ⟨441, 400, 4, 8, 76⟩,
  ⟨441, 401, 4, 8, 78⟩,
  ⟨441, 416, 6, 8, 84⟩,
  ⟨441, 417, 6, 8, 86⟩,
  ⟨441, 424, 4, 8, 84⟩,
  ⟨442, 2, 8, 4, 46⟩,
  ⟨442, 8, 8, 6, 46⟩,
  ⟨442, 10, 6, 6, 76⟩,
  ⟨442, 16, 6, 8, 48⟩,
  ⟨442, 18, 6, 8, 74⟩,
  ⟨442, 32, 8, 6, 48⟩,
  ⟨442, 34, 6, 6, 74⟩,
  ⟨442, 40, 6, 6, 76⟩,
  ⟨442, 42, 6, 8, 90⟩,
  ⟨442, 128, 6, 8, 48⟩,
  ⟨442, 130, 6, 8, 74⟩,
  ⟨442, 136, 6, 8, 74⟩,
  ⟨442, 138, 6, 8, 88⟩,
  ⟨442, 144, 6, 8, 70⟩,
  ⟨442, 146, 6, 8, 84⟩,
  ⟨442, 160, 6, 8, 72⟩,
  ⟨442, 162, 6, 8, 86⟩,
  ⟨442, 168, 6, 8, 86⟩,
  ⟨442, 170, 6, 8, 88⟩,
  ⟨442, 256, 6, 8, 48⟩,
  ⟨442, 258, 6, 8, 74⟩,
  ⟨442, 264, 6, 8, 74⟩,
  ⟨442, 266, 6, 8, 88⟩,
  ⟨442, 272, 6, 8, 70⟩,
  ⟨442, 274, 6, 8, 84⟩,
  ⟨442, 288, 6, 8, 72⟩,
  ⟨442, 290, 6, 8, 86⟩,
  ⟨442, 296, 6, 8, 86⟩,
  ⟨442, 298, 6, 8, 88⟩,
  ⟨442, 384, 6, 8, 70⟩,
  ⟨442, 386, 6, 8, 84⟩,
  ⟨442, 392, 6, 8, 84⟩,
  ⟨442, 394, 6, 8, 86⟩,
  ⟨442, 400, 4, 8, 76⟩,
  ⟨442, 402, 4, 8, 78⟩,
  ⟨442, 416, 6, 8, 82⟩,
  ⟨442, 418, 6, 8, 84⟩,
  ⟨442, 424, 4, 8, 84⟩]

theorem erdos1011PriceS10A4L7Range441Keys : erdos1011PriceS10A4L7Range441Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range441Domain 441 2 := by decide +kernel

theorem erdos1011PriceS10A4L7Range441Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range441Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range441 {R J : Nat}
    (hR : 441 ≤ R ∧ R < 443) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range441Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range441Keys erdos1011PriceS10A4L7Range441Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range441
