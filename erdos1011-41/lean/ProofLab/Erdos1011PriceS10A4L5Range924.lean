import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range924Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range924Table : List Erdos1011PriceWitness := [
  ⟨924, 4, 8, 6, 48⟩,
  ⟨924, 8, 8, 8, 48⟩,
  ⟨924, 16, 8, 6, 48⟩,
  ⟨924, 20, 6, 8, 80⟩,
  ⟨924, 128, 8, 8, 48⟩,
  ⟨924, 132, 6, 8, 78⟩,
  ⟨924, 136, 6, 8, 76⟩,
  ⟨924, 144, 6, 8, 78⟩,
  ⟨924, 148, 6, 8, 90⟩,
  ⟨924, 256, 8, 8, 48⟩,
  ⟨924, 260, 6, 8, 78⟩,
  ⟨924, 264, 6, 8, 76⟩,
  ⟨924, 272, 6, 8, 78⟩,
  ⟨924, 276, 6, 8, 90⟩,
  ⟨924, 384, 6, 8, 76⟩,
  ⟨924, 388, 6, 8, 88⟩,
  ⟨924, 392, 6, 8, 86⟩,
  ⟨924, 400, 6, 8, 88⟩,
  ⟨924, 404, 6, 8, 88⟩,
  ⟨924, 512, 8, 8, 48⟩,
  ⟨924, 516, 6, 8, 78⟩,
  ⟨924, 520, 6, 8, 76⟩,
  ⟨924, 528, 6, 8, 78⟩,
  ⟨924, 532, 6, 8, 90⟩,
  ⟨924, 640, 6, 8, 76⟩,
  ⟨924, 644, 6, 8, 88⟩,
  ⟨924, 648, 6, 8, 86⟩,
  ⟨924, 656, 6, 8, 88⟩,
  ⟨924, 660, 6, 8, 88⟩,
  ⟨924, 768, 6, 8, 76⟩,
  ⟨924, 772, 6, 8, 88⟩,
  ⟨924, 776, 6, 8, 86⟩,
  ⟨924, 784, 6, 8, 88⟩,
  ⟨924, 788, 6, 8, 88⟩,
  ⟨924, 896, 6, 8, 86⟩,
  ⟨924, 900, 6, 8, 86⟩,
  ⟨924, 904, 4, 8, 84⟩,
  ⟨924, 912, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range924Keys : erdos1011PriceS10A4L5Range924Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range924Domain 924 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range924Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range924Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range924 {R J : Nat}
    (hR : 924 ≤ R ∧ R < 925) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range924Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range924Keys erdos1011PriceS10A4L5Range924Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range924
