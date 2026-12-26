import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range335Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range335Table : List Erdos1011PriceWitness := [
  ⟨335, 1, 8, 8, 48⟩,
  ⟨335, 2, 8, 8, 48⟩,
  ⟨335, 4, 8, 8, 48⟩,
  ⟨335, 5, 6, 8, 76⟩,
  ⟨335, 8, 8, 6, 48⟩,
  ⟨335, 9, 6, 8, 78⟩,
  ⟨335, 10, 6, 8, 78⟩,
  ⟨335, 64, 8, 6, 48⟩,
  ⟨335, 66, 6, 8, 78⟩,
  ⟨335, 68, 6, 8, 78⟩,
  ⟨335, 72, 6, 8, 80⟩,
  ⟨335, 74, 6, 8, 90⟩,
  ⟨335, 256, 8, 8, 48⟩,
  ⟨335, 257, 6, 8, 76⟩,
  ⟨335, 258, 6, 8, 76⟩,
  ⟨335, 260, 6, 8, 76⟩,
  ⟨335, 261, 6, 8, 86⟩,
  ⟨335, 264, 6, 8, 78⟩,
  ⟨335, 265, 6, 8, 88⟩,
  ⟨335, 266, 6, 8, 88⟩,
  ⟨335, 320, 6, 8, 78⟩,
  ⟨335, 322, 6, 8, 88⟩,
  ⟨335, 324, 6, 8, 88⟩,
  ⟨335, 328, 6, 8, 90⟩,
  ⟨335, 330, 6, 8, 88⟩,
  ⟨336, 16, 8, 8, 24⟩,
  ⟨336, 64, 8, 8, 24⟩,
  ⟨336, 80, 8, 8, 32⟩,
  ⟨336, 256, 8, 8, 24⟩,
  ⟨336, 272, 8, 8, 32⟩,
  ⟨336, 320, 8, 8, 32⟩,
  ⟨336, 336, 0, 8, 24⟩,
  ⟨337, 1, 8, 8, 32⟩,
  ⟨337, 16, 8, 8, 32⟩,
  ⟨337, 17, 8, 8, 48⟩,
  ⟨337, 64, 8, 8, 32⟩,
  ⟨337, 80, 8, 8, 48⟩,
  ⟨337, 256, 8, 8, 32⟩,
  ⟨337, 257, 8, 8, 48⟩,
  ⟨337, 272, 8, 8, 48⟩,
  ⟨337, 273, 8, 8, 48⟩,
  ⟨337, 320, 8, 8, 48⟩,
  ⟨337, 336, 8, 8, 48⟩,
  ⟨338, 2, 8, 8, 32⟩,
  ⟨338, 16, 8, 8, 32⟩,
  ⟨338, 18, 8, 8, 48⟩,
  ⟨338, 64, 8, 8, 32⟩,
  ⟨338, 66, 8, 8, 48⟩,
  ⟨338, 80, 8, 8, 48⟩,
  ⟨338, 82, 8, 8, 48⟩,
  ⟨338, 256, 8, 8, 32⟩,
  ⟨338, 258, 8, 8, 48⟩,
  ⟨338, 272, 8, 8, 48⟩,
  ⟨338, 274, 6, 8, 46⟩,
  ⟨338, 320, 8, 8, 48⟩,
  ⟨338, 322, 8, 8, 48⟩,
  ⟨338, 336, 8, 8, 48⟩,
  ⟨338, 338, 0, 8, 32⟩,
  ⟨339, 1, 8, 8, 40⟩,
  ⟨339, 2, 8, 8, 40⟩,
  ⟨339, 16, 8, 6, 40⟩,
  ⟨339, 17, 8, 8, 64⟩,
  ⟨339, 18, 8, 8, 64⟩,
  ⟨339, 64, 8, 8, 40⟩,
  ⟨339, 66, 8, 8, 64⟩,
  ⟨339, 80, 8, 8, 64⟩,
  ⟨339, 82, 8, 8, 72⟩,
  ⟨339, 256, 8, 8, 40⟩,
  ⟨339, 257, 8, 8, 64⟩,
  ⟨339, 258, 8, 8, 64⟩,
  ⟨339, 272, 8, 8, 64⟩,
  ⟨339, 273, 6, 8, 72⟩,
  ⟨339, 274, 8, 8, 72⟩,
  ⟨339, 320, 8, 8, 64⟩,
  ⟨339, 322, 8, 8, 72⟩,
  ⟨339, 336, 8, 8, 72⟩,
  ⟨339, 338, 8, 8, 64⟩]

theorem erdos1011PriceS10A4L7Range335Keys : erdos1011PriceS10A4L7Range335Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range335Domain 335 5 := by decide +kernel

theorem erdos1011PriceS10A4L7Range335Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range335Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range335 {R J : Nat}
    (hR : 335 ≤ R ∧ R < 340) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range335Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range335Keys erdos1011PriceS10A4L7Range335Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range335
