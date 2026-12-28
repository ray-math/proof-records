import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range903Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range903Table : List Erdos1011PriceWitness := [
  ⟨903, 1, 8, 6, 48⟩,
  ⟨903, 2, 8, 8, 48⟩,
  ⟨903, 4, 8, 6, 48⟩,
  ⟨903, 5, 6, 8, 80⟩,
  ⟨903, 128, 8, 8, 48⟩,
  ⟨903, 129, 6, 8, 78⟩,
  ⟨903, 130, 6, 8, 76⟩,
  ⟨903, 132, 6, 8, 78⟩,
  ⟨903, 133, 6, 8, 90⟩,
  ⟨903, 256, 8, 8, 48⟩,
  ⟨903, 257, 6, 8, 78⟩,
  ⟨903, 258, 6, 8, 76⟩,
  ⟨903, 260, 6, 8, 78⟩,
  ⟨903, 261, 6, 8, 90⟩,
  ⟨903, 384, 6, 8, 76⟩,
  ⟨903, 385, 6, 8, 88⟩,
  ⟨903, 386, 6, 8, 86⟩,
  ⟨903, 388, 6, 8, 88⟩,
  ⟨903, 389, 6, 8, 88⟩,
  ⟨903, 512, 8, 8, 48⟩,
  ⟨903, 513, 6, 8, 78⟩,
  ⟨903, 514, 6, 8, 76⟩,
  ⟨903, 516, 6, 8, 78⟩,
  ⟨903, 517, 6, 8, 90⟩,
  ⟨903, 640, 6, 8, 76⟩,
  ⟨903, 641, 6, 8, 88⟩,
  ⟨903, 642, 6, 8, 86⟩,
  ⟨903, 644, 6, 8, 88⟩,
  ⟨903, 645, 6, 8, 88⟩,
  ⟨903, 768, 6, 8, 76⟩,
  ⟨903, 769, 6, 8, 88⟩,
  ⟨903, 770, 6, 8, 86⟩,
  ⟨903, 772, 6, 8, 88⟩,
  ⟨903, 773, 6, 8, 88⟩,
  ⟨903, 896, 6, 8, 86⟩,
  ⟨903, 897, 6, 8, 86⟩,
  ⟨903, 898, 4, 8, 84⟩,
  ⟨903, 900, 6, 8, 86⟩,
  ⟨904, 8, 8, 8, 32⟩,
  ⟨904, 128, 8, 8, 32⟩,
  ⟨904, 136, 8, 8, 48⟩,
  ⟨904, 256, 8, 8, 32⟩,
  ⟨904, 264, 8, 8, 48⟩,
  ⟨904, 384, 8, 8, 48⟩,
  ⟨904, 392, 8, 8, 48⟩,
  ⟨904, 512, 8, 8, 32⟩,
  ⟨904, 520, 8, 8, 48⟩,
  ⟨904, 640, 8, 8, 48⟩,
  ⟨904, 648, 8, 8, 48⟩,
  ⟨904, 768, 8, 8, 48⟩,
  ⟨904, 776, 8, 8, 48⟩,
  ⟨904, 896, 6, 8, 46⟩,
  ⟨904, 904, 0, 8, 32⟩]

theorem erdos1011PriceS10A4L5Range903Keys : erdos1011PriceS10A4L5Range903Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range903Domain 903 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range903Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range903Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range903 {R J : Nat}
    (hR : 903 ≤ R ∧ R < 905) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range903Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range903Keys erdos1011PriceS10A4L5Range903Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range903
