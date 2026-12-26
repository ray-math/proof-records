import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range313Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range313Table : List Erdos1011PriceWitness := [
  ⟨313, 1, 8, 8, 40⟩,
  ⟨313, 8, 8, 8, 40⟩,
  ⟨313, 9, 8, 8, 64⟩,
  ⟨313, 16, 8, 8, 40⟩,
  ⟨313, 32, 8, 8, 40⟩,
  ⟨313, 33, 8, 8, 64⟩,
  ⟨313, 40, 8, 8, 64⟩,
  ⟨313, 41, 8, 8, 72⟩,
  ⟨313, 48, 8, 8, 64⟩,
  ⟨313, 256, 8, 8, 40⟩,
  ⟨313, 257, 8, 8, 64⟩,
  ⟨313, 264, 8, 8, 64⟩,
  ⟨313, 265, 8, 8, 72⟩,
  ⟨313, 272, 8, 8, 64⟩,
  ⟨313, 288, 8, 8, 64⟩,
  ⟨313, 289, 8, 8, 72⟩,
  ⟨313, 296, 8, 8, 72⟩,
  ⟨313, 297, 8, 8, 64⟩,
  ⟨313, 304, 8, 8, 72⟩,
  ⟨314, 2, 8, 6, 40⟩,
  ⟨314, 8, 8, 8, 40⟩,
  ⟨314, 10, 8, 8, 64⟩,
  ⟨314, 16, 8, 8, 40⟩,
  ⟨314, 18, 8, 8, 64⟩,
  ⟨314, 32, 8, 8, 40⟩,
  ⟨314, 34, 8, 8, 64⟩,
  ⟨314, 40, 8, 8, 64⟩,
  ⟨314, 42, 8, 8, 72⟩,
  ⟨314, 48, 8, 8, 64⟩,
  ⟨314, 50, 8, 8, 72⟩,
  ⟨314, 256, 8, 8, 40⟩,
  ⟨314, 258, 8, 8, 64⟩,
  ⟨314, 264, 8, 8, 64⟩,
  ⟨314, 266, 8, 8, 72⟩,
  ⟨314, 272, 8, 8, 64⟩,
  ⟨314, 274, 8, 8, 72⟩,
  ⟨314, 288, 8, 8, 64⟩,
  ⟨314, 290, 8, 8, 72⟩,
  ⟨314, 296, 6, 8, 70⟩,
  ⟨314, 298, 6, 8, 64⟩,
  ⟨314, 304, 6, 8, 70⟩,
  ⟨314, 306, 6, 8, 64⟩,
  ⟨315, 1, 8, 8, 48⟩,
  ⟨315, 2, 8, 6, 48⟩,
  ⟨315, 8, 8, 6, 48⟩,
  ⟨315, 9, 8, 8, 80⟩,
  ⟨315, 10, 8, 8, 80⟩,
  ⟨315, 16, 8, 8, 48⟩,
  ⟨315, 18, 8, 8, 80⟩,
  ⟨315, 32, 8, 8, 48⟩,
  ⟨315, 33, 8, 8, 80⟩,
  ⟨315, 34, 8, 8, 80⟩,
  ⟨315, 40, 8, 8, 80⟩,
  ⟨315, 41, 6, 8, 96⟩,
  ⟨315, 42, 8, 8, 96⟩,
  ⟨315, 48, 8, 8, 80⟩,
  ⟨315, 50, 6, 8, 96⟩,
  ⟨315, 256, 8, 8, 48⟩,
  ⟨315, 257, 8, 8, 80⟩,
  ⟨315, 258, 8, 8, 80⟩,
  ⟨315, 264, 8, 8, 80⟩,
  ⟨315, 265, 6, 8, 96⟩,
  ⟨315, 266, 8, 8, 96⟩,
  ⟨315, 272, 8, 8, 80⟩,
  ⟨315, 274, 6, 8, 96⟩,
  ⟨315, 288, 8, 8, 80⟩,
  ⟨315, 289, 6, 8, 90⟩,
  ⟨315, 290, 6, 8, 96⟩,
  ⟨315, 296, 6, 8, 96⟩,
  ⟨315, 297, 6, 8, 90⟩,
  ⟨315, 298, 6, 8, 96⟩,
  ⟨315, 304, 6, 8, 90⟩,
  ⟨315, 306, 6, 8, 90⟩]

theorem erdos1011PriceS10A4L5Range313Keys : erdos1011PriceS10A4L5Range313Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range313Domain 313 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range313Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range313Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range313 {R J : Nat}
    (hR : 313 ≤ R ∧ R < 316) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range313Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range313Keys erdos1011PriceS10A4L5Range313Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range313
