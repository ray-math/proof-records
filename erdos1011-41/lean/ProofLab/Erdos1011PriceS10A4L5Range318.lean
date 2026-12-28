import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range318Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range318Table : List Erdos1011PriceWitness := [
  ⟨318, 2, 8, 6, 48⟩,
  ⟨318, 4, 8, 8, 48⟩,
  ⟨318, 8, 8, 8, 48⟩,
  ⟨318, 10, 8, 8, 80⟩,
  ⟨318, 16, 8, 6, 48⟩,
  ⟨318, 18, 8, 8, 80⟩,
  ⟨318, 20, 8, 8, 80⟩,
  ⟨318, 32, 8, 8, 48⟩,
  ⟨318, 34, 8, 8, 80⟩,
  ⟨318, 36, 8, 8, 80⟩,
  ⟨318, 40, 8, 8, 80⟩,
  ⟨318, 42, 6, 8, 96⟩,
  ⟨318, 48, 8, 8, 80⟩,
  ⟨318, 50, 8, 8, 96⟩,
  ⟨318, 52, 6, 8, 96⟩,
  ⟨318, 256, 8, 8, 48⟩,
  ⟨318, 258, 8, 8, 80⟩,
  ⟨318, 260, 8, 8, 80⟩,
  ⟨318, 264, 8, 8, 80⟩,
  ⟨318, 266, 6, 8, 96⟩,
  ⟨318, 272, 8, 8, 80⟩,
  ⟨318, 274, 8, 8, 96⟩,
  ⟨318, 276, 6, 8, 96⟩,
  ⟨318, 288, 8, 8, 80⟩,
  ⟨318, 290, 6, 8, 96⟩,
  ⟨318, 292, 6, 8, 90⟩,
  ⟨318, 296, 6, 8, 90⟩,
  ⟨318, 298, 6, 8, 90⟩,
  ⟨318, 304, 6, 8, 96⟩,
  ⟨318, 306, 6, 8, 96⟩,
  ⟨318, 308, 6, 8, 90⟩,
  ⟨319, 1, 6, 6, 56⟩,
  ⟨319, 2, 6, 6, 56⟩,
  ⟨319, 4, 6, 6, 56⟩,
  ⟨319, 5, 6, 8, 86⟩,
  ⟨319, 8, 6, 6, 56⟩,
  ⟨319, 9, 6, 8, 86⟩,
  ⟨319, 10, 6, 8, 86⟩,
  ⟨319, 16, 6, 6, 56⟩,
  ⟨319, 18, 6, 8, 86⟩,
  ⟨319, 20, 6, 8, 86⟩,
  ⟨319, 32, 6, 6, 56⟩,
  ⟨319, 33, 6, 8, 86⟩,
  ⟨319, 34, 6, 8, 86⟩,
  ⟨319, 36, 6, 8, 86⟩,
  ⟨319, 37, 6, 8, 104⟩,
  ⟨319, 40, 6, 8, 86⟩,
  ⟨319, 41, 6, 8, 104⟩,
  ⟨319, 42, 6, 8, 104⟩,
  ⟨319, 48, 6, 8, 86⟩,
  ⟨319, 50, 6, 8, 104⟩,
  ⟨319, 52, 6, 8, 104⟩,
  ⟨319, 256, 6, 6, 56⟩,
  ⟨319, 257, 6, 8, 86⟩,
  ⟨319, 258, 6, 8, 86⟩,
  ⟨319, 260, 6, 8, 86⟩,
  ⟨319, 261, 6, 8, 104⟩,
  ⟨319, 264, 6, 8, 86⟩,
  ⟨319, 265, 6, 8, 104⟩,
  ⟨319, 266, 6, 8, 104⟩,
  ⟨319, 272, 6, 8, 86⟩,
  ⟨319, 274, 6, 8, 104⟩,
  ⟨319, 276, 6, 8, 104⟩,
  ⟨319, 288, 6, 8, 86⟩,
  ⟨319, 289, 6, 8, 104⟩,
  ⟨319, 290, 6, 8, 104⟩,
  ⟨319, 292, 6, 8, 104⟩,
  ⟨319, 293, 4, 8, 110⟩,
  ⟨319, 296, 6, 8, 104⟩,
  ⟨319, 297, 4, 8, 110⟩,
  ⟨319, 298, 4, 8, 110⟩,
  ⟨319, 304, 6, 8, 104⟩,
  ⟨319, 306, 4, 8, 110⟩,
  ⟨319, 308, 4, 8, 110⟩,
  ⟨320, 64, 8, 8, 16⟩,
  ⟨320, 256, 8, 8, 16⟩,
  ⟨320, 320, 0, 8, 16⟩]

theorem erdos1011PriceS10A4L5Range318Keys : erdos1011PriceS10A4L5Range318Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range318Domain 318 3 := by decide +kernel

theorem erdos1011PriceS10A4L5Range318Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range318Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range318 {R J : Nat}
    (hR : 318 ≤ R ∧ R < 321) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range318Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range318Keys erdos1011PriceS10A4L5Range318Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range318
