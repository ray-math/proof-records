import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range113Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range113Table : List Erdos1011PriceWitness := [
  ⟨113, 1, 8, 8, 32⟩,
  ⟨113, 16, 8, 8, 32⟩,
  ⟨113, 32, 8, 8, 32⟩,
  ⟨113, 33, 8, 8, 48⟩,
  ⟨113, 48, 8, 8, 48⟩,
  ⟨113, 64, 8, 8, 32⟩,
  ⟨113, 65, 8, 8, 48⟩,
  ⟨113, 80, 8, 8, 48⟩,
  ⟨113, 96, 6, 8, 48⟩,
  ⟨113, 97, 6, 8, 46⟩,
  ⟨113, 112, 6, 8, 46⟩,
  ⟨114, 2, 8, 6, 32⟩,
  ⟨114, 16, 8, 6, 32⟩,
  ⟨114, 18, 8, 8, 48⟩,
  ⟨114, 32, 8, 8, 32⟩,
  ⟨114, 34, 8, 8, 48⟩,
  ⟨114, 48, 8, 8, 48⟩,
  ⟨114, 50, 8, 8, 48⟩,
  ⟨114, 64, 8, 8, 32⟩,
  ⟨114, 66, 8, 8, 48⟩,
  ⟨114, 80, 8, 8, 48⟩,
  ⟨114, 82, 8, 8, 48⟩,
  ⟨114, 96, 6, 8, 44⟩,
  ⟨114, 98, 6, 8, 44⟩,
  ⟨114, 112, 6, 8, 44⟩,
  ⟨114, 114, 0, 8, 32⟩,
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 6, 40⟩,
  ⟨115, 16, 8, 6, 40⟩,
  ⟨115, 18, 6, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 6, 8, 60⟩,
  ⟨115, 34, 6, 8, 62⟩,
  ⟨115, 48, 6, 8, 62⟩,
  ⟨115, 50, 6, 8, 68⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 65, 6, 8, 60⟩,
  ⟨115, 66, 6, 8, 62⟩,
  ⟨115, 80, 6, 8, 62⟩,
  ⟨115, 82, 6, 8, 68⟩,
  ⟨115, 96, 6, 8, 60⟩,
  ⟨115, 97, 6, 8, 64⟩,
  ⟨115, 98, 6, 8, 66⟩,
  ⟨115, 112, 6, 8, 66⟩,
  ⟨115, 114, 6, 8, 60⟩,
  ⟨116, 4, 8, 6, 32⟩,
  ⟨116, 16, 8, 6, 32⟩,
  ⟨116, 20, 8, 8, 48⟩,
  ⟨116, 32, 8, 8, 32⟩,
  ⟨116, 36, 8, 8, 48⟩,
  ⟨116, 48, 8, 8, 48⟩,
  ⟨116, 52, 8, 8, 48⟩,
  ⟨116, 64, 8, 8, 32⟩,
  ⟨116, 68, 8, 8, 48⟩,
  ⟨116, 80, 8, 8, 48⟩,
  ⟨116, 84, 8, 8, 48⟩,
  ⟨116, 96, 6, 8, 44⟩,
  ⟨116, 100, 6, 8, 44⟩,
  ⟨116, 112, 6, 8, 44⟩,
  ⟨116, 116, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range113Keys : erdos1011PriceS9A4L5Range113Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range113Domain 113 4 := by decide +kernel

theorem erdos1011PriceS9A4L5Range113Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range113Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range113 {R J : Nat}
    (hR : 113 ≤ R ∧ R < 117) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range113Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range113Keys erdos1011PriceS9A4L5Range113Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range113
