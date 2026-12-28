import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range907Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range907Table : List Erdos1011PriceWitness := [
  ⟨907, 1, 8, 6, 48⟩,
  ⟨907, 2, 8, 6, 48⟩,
  ⟨907, 8, 8, 4, 46⟩,
  ⟨907, 9, 8, 6, 80⟩,
  ⟨907, 10, 8, 6, 80⟩,
  ⟨907, 128, 8, 8, 48⟩,
  ⟨907, 129, 8, 8, 80⟩,
  ⟨907, 130, 8, 8, 80⟩,
  ⟨907, 136, 8, 8, 80⟩,
  ⟨907, 137, 6, 8, 96⟩,
  ⟨907, 138, 6, 8, 96⟩,
  ⟨907, 256, 8, 8, 48⟩,
  ⟨907, 257, 8, 8, 80⟩,
  ⟨907, 258, 8, 8, 80⟩,
  ⟨907, 264, 8, 8, 80⟩,
  ⟨907, 265, 6, 8, 96⟩,
  ⟨907, 266, 6, 8, 96⟩,
  ⟨907, 384, 6, 8, 76⟩,
  ⟨907, 385, 6, 8, 88⟩,
  ⟨907, 386, 6, 8, 88⟩,
  ⟨907, 392, 6, 8, 90⟩,
  ⟨907, 393, 6, 8, 90⟩,
  ⟨907, 394, 6, 8, 90⟩,
  ⟨907, 512, 8, 8, 48⟩,
  ⟨907, 513, 8, 8, 80⟩,
  ⟨907, 514, 8, 8, 80⟩,
  ⟨907, 520, 8, 8, 80⟩,
  ⟨907, 521, 6, 8, 96⟩,
  ⟨907, 522, 6, 8, 96⟩,
  ⟨907, 640, 6, 8, 76⟩,
  ⟨907, 641, 6, 8, 88⟩,
  ⟨907, 642, 6, 8, 88⟩,
  ⟨907, 648, 6, 8, 90⟩,
  ⟨907, 649, 6, 8, 90⟩,
  ⟨907, 650, 6, 8, 90⟩,
  ⟨907, 768, 6, 8, 76⟩,
  ⟨907, 769, 6, 8, 88⟩,
  ⟨907, 770, 6, 8, 88⟩,
  ⟨907, 776, 6, 8, 90⟩,
  ⟨907, 777, 6, 8, 90⟩,
  ⟨907, 778, 6, 8, 90⟩,
  ⟨907, 896, 4, 8, 82⟩,
  ⟨907, 897, 4, 8, 76⟩,
  ⟨907, 898, 4, 8, 76⟩,
  ⟨907, 904, 4, 8, 84⟩,
  ⟨908, 4, 8, 8, 40⟩,
  ⟨908, 8, 8, 8, 40⟩,
  ⟨908, 128, 8, 8, 40⟩,
  ⟨908, 132, 8, 8, 64⟩,
  ⟨908, 136, 8, 8, 64⟩,
  ⟨908, 256, 8, 8, 40⟩,
  ⟨908, 260, 8, 8, 64⟩,
  ⟨908, 264, 8, 8, 64⟩,
  ⟨908, 384, 8, 8, 64⟩,
  ⟨908, 388, 8, 8, 72⟩,
  ⟨908, 392, 8, 8, 72⟩,
  ⟨908, 512, 8, 8, 40⟩,
  ⟨908, 516, 8, 8, 64⟩,
  ⟨908, 520, 8, 8, 64⟩,
  ⟨908, 640, 8, 8, 64⟩,
  ⟨908, 644, 8, 8, 72⟩,
  ⟨908, 648, 8, 8, 72⟩,
  ⟨908, 768, 8, 8, 64⟩,
  ⟨908, 772, 8, 8, 72⟩,
  ⟨908, 776, 8, 8, 72⟩,
  ⟨908, 896, 6, 8, 68⟩,
  ⟨908, 900, 6, 8, 60⟩,
  ⟨908, 904, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L5Range907Keys : erdos1011PriceS10A4L5Range907Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range907Domain 907 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range907Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range907Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range907 {R J : Nat}
    (hR : 907 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range907Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range907Keys erdos1011PriceS10A4L5Range907Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range907
