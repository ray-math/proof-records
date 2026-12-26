import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range925Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range925Table : List Erdos1011PriceWitness := [
  ⟨925, 1, 6, 4, 52⟩,
  ⟨925, 4, 6, 4, 52⟩,
  ⟨925, 5, 6, 6, 84⟩,
  ⟨925, 8, 6, 6, 52⟩,
  ⟨925, 9, 6, 6, 84⟩,
  ⟨925, 16, 6, 6, 52⟩,
  ⟨925, 20, 6, 6, 84⟩,
  ⟨925, 128, 6, 6, 52⟩,
  ⟨925, 129, 6, 6, 84⟩,
  ⟨925, 132, 6, 6, 84⟩,
  ⟨925, 133, 6, 8, 104⟩,
  ⟨925, 136, 6, 8, 82⟩,
  ⟨925, 137, 6, 8, 102⟩,
  ⟨925, 144, 6, 8, 82⟩,
  ⟨925, 148, 6, 8, 102⟩,
  ⟨925, 256, 6, 6, 52⟩,
  ⟨925, 257, 6, 6, 84⟩,
  ⟨925, 260, 6, 6, 84⟩,
  ⟨925, 261, 6, 8, 104⟩,
  ⟨925, 264, 6, 8, 82⟩,
  ⟨925, 265, 6, 8, 102⟩,
  ⟨925, 272, 6, 8, 82⟩,
  ⟨925, 276, 6, 8, 102⟩,
  ⟨925, 384, 6, 8, 82⟩,
  ⟨925, 385, 6, 8, 102⟩,
  ⟨925, 388, 6, 8, 102⟩,
  ⟨925, 389, 4, 8, 110⟩,
  ⟨925, 392, 4, 8, 96⟩,
  ⟨925, 393, 4, 8, 102⟩,
  ⟨925, 400, 4, 8, 96⟩,
  ⟨925, 404, 4, 8, 102⟩,
  ⟨925, 512, 6, 6, 52⟩,
  ⟨925, 513, 6, 6, 84⟩,
  ⟨925, 516, 6, 6, 84⟩,
  ⟨925, 517, 6, 8, 104⟩,
  ⟨925, 520, 6, 8, 82⟩,
  ⟨925, 521, 6, 8, 102⟩,
  ⟨925, 528, 6, 8, 82⟩,
  ⟨925, 532, 6, 8, 102⟩,
  ⟨925, 640, 6, 8, 82⟩,
  ⟨925, 641, 6, 8, 102⟩,
  ⟨925, 644, 6, 8, 102⟩,
  ⟨925, 645, 4, 8, 110⟩,
  ⟨925, 648, 4, 8, 96⟩,
  ⟨925, 649, 4, 8, 102⟩,
  ⟨925, 656, 4, 8, 96⟩,
  ⟨925, 660, 4, 8, 102⟩,
  ⟨925, 768, 6, 8, 82⟩,
  ⟨925, 769, 6, 8, 102⟩,
  ⟨925, 772, 6, 8, 102⟩,
  ⟨925, 773, 4, 8, 110⟩,
  ⟨925, 776, 4, 8, 96⟩,
  ⟨925, 777, 4, 8, 102⟩,
  ⟨925, 784, 4, 8, 96⟩,
  ⟨925, 788, 4, 8, 102⟩,
  ⟨925, 896, 4, 8, 96⟩,
  ⟨925, 897, 4, 8, 102⟩,
  ⟨925, 900, 4, 8, 102⟩,
  ⟨925, 904, 4, 8, 94⟩,
  ⟨925, 912, 4, 8, 94⟩]

theorem erdos1011PriceS10A4L5Range925Keys : erdos1011PriceS10A4L5Range925Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range925Domain 925 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range925Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range925Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range925 {R J : Nat}
    (hR : 925 ≤ R ∧ R < 926) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range925Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range925Keys erdos1011PriceS10A4L5Range925Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range925
