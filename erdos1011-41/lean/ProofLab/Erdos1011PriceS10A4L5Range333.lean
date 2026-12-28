import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range333Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range333Table : List Erdos1011PriceWitness := [
  ⟨333, 1, 8, 6, 40⟩,
  ⟨333, 4, 8, 8, 40⟩,
  ⟨333, 5, 8, 8, 64⟩,
  ⟨333, 8, 8, 8, 40⟩,
  ⟨333, 9, 8, 8, 64⟩,
  ⟨333, 64, 8, 8, 40⟩,
  ⟨333, 65, 8, 8, 64⟩,
  ⟨333, 68, 8, 8, 64⟩,
  ⟨333, 69, 8, 8, 72⟩,
  ⟨333, 72, 8, 8, 64⟩,
  ⟨333, 73, 8, 8, 72⟩,
  ⟨333, 256, 8, 8, 40⟩,
  ⟨333, 257, 8, 8, 64⟩,
  ⟨333, 260, 8, 8, 64⟩,
  ⟨333, 261, 8, 8, 72⟩,
  ⟨333, 264, 8, 8, 64⟩,
  ⟨333, 265, 8, 8, 72⟩,
  ⟨333, 320, 8, 8, 64⟩,
  ⟨333, 321, 8, 8, 72⟩,
  ⟨333, 324, 6, 8, 70⟩,
  ⟨333, 325, 6, 8, 64⟩,
  ⟨333, 328, 6, 8, 70⟩,
  ⟨333, 329, 6, 8, 64⟩,
  ⟨334, 2, 8, 8, 40⟩,
  ⟨334, 4, 8, 8, 40⟩,
  ⟨334, 8, 8, 8, 40⟩,
  ⟨334, 10, 8, 8, 64⟩,
  ⟨334, 64, 8, 8, 40⟩,
  ⟨334, 66, 8, 8, 64⟩,
  ⟨334, 68, 8, 8, 64⟩,
  ⟨334, 72, 8, 8, 64⟩,
  ⟨334, 74, 8, 8, 72⟩,
  ⟨334, 256, 8, 8, 40⟩,
  ⟨334, 258, 8, 8, 64⟩,
  ⟨334, 260, 8, 8, 64⟩,
  ⟨334, 264, 8, 8, 64⟩,
  ⟨334, 266, 8, 8, 72⟩,
  ⟨334, 320, 8, 8, 64⟩,
  ⟨334, 322, 8, 8, 72⟩,
  ⟨334, 324, 8, 8, 72⟩,
  ⟨334, 328, 8, 8, 72⟩,
  ⟨334, 330, 8, 8, 64⟩,
  ⟨335, 1, 8, 6, 48⟩,
  ⟨335, 2, 8, 8, 48⟩,
  ⟨335, 4, 8, 8, 48⟩,
  ⟨335, 5, 8, 8, 80⟩,
  ⟨335, 8, 8, 6, 48⟩,
  ⟨335, 9, 8, 8, 80⟩,
  ⟨335, 10, 8, 8, 80⟩,
  ⟨335, 64, 8, 8, 48⟩,
  ⟨335, 65, 8, 8, 80⟩,
  ⟨335, 66, 8, 8, 80⟩,
  ⟨335, 68, 8, 8, 80⟩,
  ⟨335, 69, 6, 8, 96⟩,
  ⟨335, 72, 8, 8, 80⟩,
  ⟨335, 73, 8, 8, 96⟩,
  ⟨335, 74, 6, 8, 96⟩,
  ⟨335, 256, 8, 8, 48⟩,
  ⟨335, 257, 8, 8, 80⟩,
  ⟨335, 258, 8, 8, 80⟩,
  ⟨335, 260, 8, 8, 80⟩,
  ⟨335, 261, 6, 8, 96⟩,
  ⟨335, 264, 8, 8, 80⟩,
  ⟨335, 265, 8, 8, 96⟩,
  ⟨335, 266, 6, 8, 96⟩,
  ⟨335, 320, 8, 8, 80⟩,
  ⟨335, 321, 6, 8, 96⟩,
  ⟨335, 322, 6, 8, 90⟩,
  ⟨335, 324, 6, 8, 90⟩,
  ⟨335, 325, 6, 8, 90⟩,
  ⟨335, 328, 6, 8, 96⟩,
  ⟨335, 329, 6, 8, 96⟩,
  ⟨335, 330, 6, 8, 90⟩,
  ⟨336, 16, 8, 8, 24⟩,
  ⟨336, 64, 8, 8, 24⟩,
  ⟨336, 80, 8, 8, 32⟩,
  ⟨336, 256, 8, 8, 24⟩,
  ⟨336, 272, 8, 8, 32⟩,
  ⟨336, 320, 8, 8, 32⟩,
  ⟨336, 336, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L5Range333Keys : erdos1011PriceS10A4L5Range333Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range333Domain 333 4 := by decide +kernel

theorem erdos1011PriceS10A4L5Range333Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range333Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range333 {R J : Nat}
    (hR : 333 ≤ R ∧ R < 337) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range333Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range333Keys erdos1011PriceS10A4L5Range333Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range333
