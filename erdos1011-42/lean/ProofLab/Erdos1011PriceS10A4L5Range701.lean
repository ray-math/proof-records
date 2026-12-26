import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range701Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range701Table : List Erdos1011PriceWitness := [
  ⟨701, 1, 6, 4, 52⟩,
  ⟨701, 4, 6, 4, 52⟩,
  ⟨701, 5, 6, 6, 84⟩,
  ⟨701, 8, 6, 6, 52⟩,
  ⟨701, 9, 6, 6, 84⟩,
  ⟨701, 16, 6, 6, 52⟩,
  ⟨701, 20, 6, 6, 84⟩,
  ⟨701, 32, 6, 6, 52⟩,
  ⟨701, 33, 6, 6, 84⟩,
  ⟨701, 36, 6, 6, 84⟩,
  ⟨701, 37, 6, 8, 104⟩,
  ⟨701, 40, 6, 8, 82⟩,
  ⟨701, 41, 6, 8, 102⟩,
  ⟨701, 48, 6, 8, 82⟩,
  ⟨701, 52, 6, 8, 102⟩,
  ⟨701, 128, 6, 6, 52⟩,
  ⟨701, 129, 6, 6, 84⟩,
  ⟨701, 132, 6, 6, 84⟩,
  ⟨701, 133, 6, 8, 104⟩,
  ⟨701, 136, 6, 8, 82⟩,
  ⟨701, 137, 6, 8, 102⟩,
  ⟨701, 144, 6, 8, 82⟩,
  ⟨701, 148, 6, 8, 102⟩,
  ⟨701, 160, 6, 8, 82⟩,
  ⟨701, 161, 6, 8, 102⟩,
  ⟨701, 164, 6, 8, 102⟩,
  ⟨701, 165, 4, 8, 110⟩,
  ⟨701, 168, 4, 8, 96⟩,
  ⟨701, 169, 4, 8, 102⟩,
  ⟨701, 176, 4, 8, 96⟩,
  ⟨701, 180, 4, 8, 102⟩,
  ⟨701, 512, 6, 6, 52⟩,
  ⟨701, 513, 6, 6, 84⟩,
  ⟨701, 516, 6, 6, 84⟩,
  ⟨701, 517, 6, 8, 104⟩,
  ⟨701, 520, 6, 8, 82⟩,
  ⟨701, 521, 6, 8, 102⟩,
  ⟨701, 528, 6, 8, 82⟩,
  ⟨701, 532, 6, 8, 102⟩,
  ⟨701, 544, 6, 8, 82⟩,
  ⟨701, 545, 6, 8, 102⟩,
  ⟨701, 548, 6, 8, 102⟩,
  ⟨701, 549, 4, 8, 110⟩,
  ⟨701, 552, 4, 8, 96⟩,
  ⟨701, 553, 4, 8, 102⟩,
  ⟨701, 560, 4, 8, 96⟩,
  ⟨701, 564, 4, 8, 102⟩,
  ⟨701, 640, 6, 8, 82⟩,
  ⟨701, 641, 6, 8, 102⟩,
  ⟨701, 644, 6, 8, 102⟩,
  ⟨701, 645, 4, 8, 110⟩,
  ⟨701, 648, 4, 8, 96⟩,
  ⟨701, 649, 4, 8, 102⟩,
  ⟨701, 656, 4, 8, 96⟩,
  ⟨701, 660, 4, 8, 102⟩,
  ⟨701, 672, 4, 8, 96⟩,
  ⟨701, 673, 4, 8, 102⟩,
  ⟨701, 676, 4, 8, 102⟩,
  ⟨701, 680, 4, 8, 94⟩,
  ⟨701, 688, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range701Keys : erdos1011PriceS10A4L5Range701Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range701Domain 701 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range701Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range701Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range701 {R J : Nat}
    (hR : 701 ≤ R ∧ R < 702) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range701Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range701Keys erdos1011PriceS10A4L5Range701Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range701
