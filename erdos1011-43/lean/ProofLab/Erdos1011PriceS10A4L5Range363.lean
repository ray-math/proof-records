import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range363Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range363Table : List Erdos1011PriceWitness := [
  ⟨363, 1, 8, 6, 48⟩,
  ⟨363, 2, 8, 6, 48⟩,
  ⟨363, 8, 8, 4, 46⟩,
  ⟨363, 9, 8, 6, 80⟩,
  ⟨363, 10, 8, 6, 80⟩,
  ⟨363, 32, 8, 8, 48⟩,
  ⟨363, 33, 8, 8, 80⟩,
  ⟨363, 34, 8, 8, 80⟩,
  ⟨363, 40, 8, 8, 80⟩,
  ⟨363, 41, 6, 8, 96⟩,
  ⟨363, 42, 6, 8, 96⟩,
  ⟨363, 64, 8, 8, 48⟩,
  ⟨363, 65, 8, 8, 80⟩,
  ⟨363, 66, 8, 8, 80⟩,
  ⟨363, 72, 8, 8, 80⟩,
  ⟨363, 73, 6, 8, 96⟩,
  ⟨363, 74, 6, 8, 96⟩,
  ⟨363, 96, 6, 8, 76⟩,
  ⟨363, 97, 6, 8, 88⟩,
  ⟨363, 98, 6, 8, 88⟩,
  ⟨363, 104, 6, 8, 90⟩,
  ⟨363, 105, 6, 8, 90⟩,
  ⟨363, 106, 6, 8, 90⟩,
  ⟨363, 256, 8, 8, 48⟩,
  ⟨363, 257, 8, 8, 80⟩,
  ⟨363, 258, 8, 8, 80⟩,
  ⟨363, 264, 8, 8, 80⟩,
  ⟨363, 265, 6, 8, 96⟩,
  ⟨363, 266, 6, 8, 96⟩,
  ⟨363, 288, 6, 8, 76⟩,
  ⟨363, 289, 6, 8, 88⟩,
  ⟨363, 290, 6, 8, 88⟩,
  ⟨363, 296, 6, 8, 90⟩,
  ⟨363, 297, 6, 8, 90⟩,
  ⟨363, 298, 6, 8, 90⟩,
  ⟨363, 320, 6, 8, 76⟩,
  ⟨363, 321, 6, 8, 88⟩,
  ⟨363, 322, 6, 8, 88⟩,
  ⟨363, 328, 6, 8, 90⟩,
  ⟨363, 329, 6, 8, 90⟩,
  ⟨363, 330, 6, 8, 90⟩,
  ⟨363, 352, 4, 8, 82⟩,
  ⟨363, 353, 4, 8, 76⟩,
  ⟨363, 354, 4, 8, 76⟩,
  ⟨363, 360, 4, 8, 84⟩,
  ⟨364, 4, 8, 8, 40⟩,
  ⟨364, 8, 8, 8, 40⟩,
  ⟨364, 32, 8, 8, 40⟩,
  ⟨364, 36, 8, 8, 64⟩,
  ⟨364, 40, 8, 8, 64⟩,
  ⟨364, 64, 8, 8, 40⟩,
  ⟨364, 68, 8, 8, 64⟩,
  ⟨364, 72, 8, 8, 64⟩,
  ⟨364, 96, 8, 8, 64⟩,
  ⟨364, 100, 8, 8, 72⟩,
  ⟨364, 104, 8, 8, 72⟩,
  ⟨364, 256, 8, 8, 40⟩,
  ⟨364, 260, 8, 8, 64⟩,
  ⟨364, 264, 8, 8, 64⟩,
  ⟨364, 288, 8, 8, 64⟩,
  ⟨364, 292, 8, 8, 72⟩,
  ⟨364, 296, 8, 8, 72⟩,
  ⟨364, 320, 8, 8, 64⟩,
  ⟨364, 324, 8, 8, 72⟩,
  ⟨364, 328, 8, 8, 72⟩,
  ⟨364, 352, 6, 8, 68⟩,
  ⟨364, 356, 6, 8, 60⟩,
  ⟨364, 360, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range363Keys : erdos1011PriceS10A4L5Range363Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range363Domain 363 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range363Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range363Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range363 {R J : Nat}
    (hR : 363 ≤ R ∧ R < 365) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range363Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range363Keys erdos1011PriceS10A4L5Range363Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range363
