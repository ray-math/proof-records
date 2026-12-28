import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range337Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range337Table : List Erdos1011PriceWitness := [
  ⟨337, 1, 8, 8, 32⟩,
  ⟨337, 16, 8, 8, 32⟩,
  ⟨337, 64, 8, 8, 32⟩,
  ⟨337, 65, 8, 8, 48⟩,
  ⟨337, 80, 8, 8, 48⟩,
  ⟨337, 256, 8, 8, 32⟩,
  ⟨337, 257, 8, 8, 48⟩,
  ⟨337, 272, 8, 8, 48⟩,
  ⟨337, 320, 8, 8, 48⟩,
  ⟨337, 321, 8, 8, 48⟩,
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
  ⟨338, 274, 8, 8, 48⟩,
  ⟨338, 320, 8, 8, 48⟩,
  ⟨338, 322, 8, 8, 48⟩,
  ⟨338, 336, 8, 8, 48⟩,
  ⟨338, 338, 0, 8, 32⟩,
  ⟨339, 1, 8, 8, 40⟩,
  ⟨339, 2, 8, 8, 40⟩,
  ⟨339, 16, 8, 8, 40⟩,
  ⟨339, 18, 8, 8, 64⟩,
  ⟨339, 64, 8, 8, 40⟩,
  ⟨339, 65, 8, 8, 64⟩,
  ⟨339, 66, 8, 8, 64⟩,
  ⟨339, 80, 8, 8, 64⟩,
  ⟨339, 82, 8, 8, 72⟩,
  ⟨339, 256, 8, 8, 40⟩,
  ⟨339, 257, 8, 8, 64⟩,
  ⟨339, 258, 8, 8, 64⟩,
  ⟨339, 272, 8, 8, 64⟩,
  ⟨339, 274, 8, 8, 72⟩,
  ⟨339, 320, 8, 8, 64⟩,
  ⟨339, 321, 8, 8, 72⟩,
  ⟨339, 322, 8, 8, 72⟩,
  ⟨339, 336, 8, 8, 72⟩,
  ⟨339, 338, 8, 8, 64⟩,
  ⟨340, 4, 8, 8, 32⟩,
  ⟨340, 16, 8, 8, 32⟩,
  ⟨340, 20, 8, 8, 48⟩,
  ⟨340, 64, 8, 8, 32⟩,
  ⟨340, 68, 8, 8, 48⟩,
  ⟨340, 80, 8, 8, 48⟩,
  ⟨340, 84, 8, 8, 48⟩,
  ⟨340, 256, 8, 8, 32⟩,
  ⟨340, 260, 8, 8, 48⟩,
  ⟨340, 272, 8, 8, 48⟩,
  ⟨340, 276, 8, 8, 48⟩,
  ⟨340, 320, 8, 8, 48⟩,
  ⟨340, 324, 8, 8, 48⟩,
  ⟨340, 336, 8, 8, 48⟩,
  ⟨340, 340, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range337Keys : erdos1011PriceS10A4L5Range337Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range337Domain 337 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range337Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range337Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range337 {R J : Nat}
    (hR : 337 ≤ R ∧ R < 341) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range337Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range337Keys erdos1011PriceS10A4L5Range337Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range337
