import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range462Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range462Table : List Erdos1011PriceWitness := [
  ⟨462, 2, 8, 6, 48⟩,
  ⟨462, 4, 8, 8, 48⟩,
  ⟨462, 8, 8, 6, 48⟩,
  ⟨462, 10, 6, 8, 80⟩,
  ⟨462, 64, 8, 8, 48⟩,
  ⟨462, 66, 6, 8, 78⟩,
  ⟨462, 68, 6, 8, 76⟩,
  ⟨462, 72, 6, 8, 78⟩,
  ⟨462, 74, 6, 8, 90⟩,
  ⟨462, 128, 8, 8, 48⟩,
  ⟨462, 130, 6, 8, 78⟩,
  ⟨462, 132, 6, 8, 76⟩,
  ⟨462, 136, 6, 8, 78⟩,
  ⟨462, 138, 6, 8, 90⟩,
  ⟨462, 192, 6, 8, 76⟩,
  ⟨462, 194, 6, 8, 88⟩,
  ⟨462, 196, 6, 8, 86⟩,
  ⟨462, 200, 6, 8, 88⟩,
  ⟨462, 202, 6, 8, 88⟩,
  ⟨462, 256, 8, 8, 48⟩,
  ⟨462, 258, 6, 8, 78⟩,
  ⟨462, 260, 6, 8, 76⟩,
  ⟨462, 264, 6, 8, 78⟩,
  ⟨462, 266, 6, 8, 90⟩,
  ⟨462, 320, 6, 8, 76⟩,
  ⟨462, 322, 6, 8, 88⟩,
  ⟨462, 324, 6, 8, 86⟩,
  ⟨462, 328, 6, 8, 88⟩,
  ⟨462, 330, 6, 8, 88⟩,
  ⟨462, 384, 6, 8, 76⟩,
  ⟨462, 386, 6, 8, 88⟩,
  ⟨462, 388, 6, 8, 86⟩,
  ⟨462, 392, 6, 8, 88⟩,
  ⟨462, 394, 6, 8, 88⟩,
  ⟨462, 448, 6, 8, 86⟩,
  ⟨462, 450, 6, 8, 86⟩,
  ⟨462, 452, 4, 8, 84⟩,
  ⟨462, 456, 6, 8, 86⟩]

theorem erdos1011PriceS10A4L5Range462Keys : erdos1011PriceS10A4L5Range462Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range462Domain 462 1 := by decide +kernel

theorem erdos1011PriceS10A4L5Range462Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range462Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range462 {R J : Nat}
    (hR : 462 ≤ R ∧ R < 463) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range462Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range462Keys erdos1011PriceS10A4L5Range462Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range462
